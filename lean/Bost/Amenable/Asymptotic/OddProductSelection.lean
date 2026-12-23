module

public import Bost.Amenable.Asymptotic.OddProductData

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G} (E : HilbertObj B)
  (π : A.alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable)

local instance oddSelectionCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "D" => E.module.hilbert.adjointable
local notation "W" => E.suspension.suspension.module.hilbert.adjointable

def squareSymbol (T : D) : SquareField E :=
  innerSymbol E T * innerSymbol E T -
    innerScalar E cosineWeight.toBCF * innerScalar E cosineWeight.toBCF

def commutatorSymbol (R T : D) : SquareField E :=
  outerSymbol E R * innerSymbol E T - innerSymbol E T * outerSymbol E R

def annihilatedSquare (T : D) : W := biHom E (squareSymbol E T)

def annihilatedCommutator (R T : D) : W := biHom E (commutatorSymbol E R T)

def annihilatedTranslate (T : D) (g : G) : W := innerField E (E.module.translate g T - T)

def annihilatedSet (R T : D) : Set W :=
  {annihilatedSquare E T, annihilatedCommutator E R T} ∪ range (annihilatedTranslate E T)

def commutingSet (R T M N : D) : Set W :=
  {outerField E R, innerField E T, doubleField E (M * R), doubleField E (N * T)}

theorem translateSquare_sub (g : G) (U V : SquareField E) :
    translateSquare E g (U - V) = translateSquare E g U - translateSquare E g V :=
  BoundedContinuousFunction.ext fun s => BoundedContinuousFunction.ext fun r =>
    map_sub (multiplierAction E.module g) (U s r) (V s r)

theorem translateSquare_innerSymbol (g : G) (S : D) :
    translateSquare E g (innerSymbol E S) = innerSymbol E (E.module.translate g S) := by
  rw [innerSymbol, translateSquare_mul, translateSquare_innerScalar,
    translateSquare_squareConstant]
  rfl

theorem translateSquare_outerSymbol (g : G) (S : D) :
    translateSquare E g (outerSymbol E S) = outerSymbol E (E.module.translate g S) := by
  rw [outerSymbol, translateSquare_mul, translateSquare_outerScalar,
    translateSquare_squareConstant]
  rfl

theorem translate_annihilatedSquare (g : G) (T : D) :
    E.suspension.suspension.module.translate g (annihilatedSquare E T) =
      annihilatedSquare E (E.module.translate g T) := by
  refine (translate_biHom E g (squareSymbol E T)).trans (congrArg (biHom E) ?_)
  rw [squareSymbol, translateSquare_sub, translateSquare_mul, translateSquare_mul,
    translateSquare_innerSymbol, translateSquare_innerScalar]
  rfl

theorem translate_annihilatedCommutator (g : G) (R T : D) :
    E.suspension.suspension.module.translate g (annihilatedCommutator E R T) =
      annihilatedCommutator E (E.module.translate g R) (E.module.translate g T) := by
  refine (translate_biHom E g (commutatorSymbol E R T)).trans (congrArg (biHom E) ?_)
  rw [commutatorSymbol, translateSquare_sub, translateSquare_mul, translateSquare_mul,
    translateSquare_innerSymbol, translateSquare_outerSymbol]
  rfl

theorem continuous_annihilatedSquare {f : G → D} (hf : Continuous f) :
    Continuous fun g => annihilatedSquare E (f g) := by
  have e (g : G) : annihilatedSquare E (f g) =
      innerField E (f g) * innerField E (f g) - biHom E (innerScalar E cosineWeight.toBCF *
        innerScalar E cosineWeight.toBCF) := by
    refine (map_sub (biHom E) _ _).trans ?_
    exact congrArg (· - biHom E (innerScalar E cosineWeight.toBCF *
      innerScalar E cosineWeight.toBCF)) (map_mul (biHom E) _ _)
  refine Continuous.congr ?_ fun g => (e g).symm
  exact ((continuous_innerField E hf).mul (continuous_innerField E hf)).sub continuous_const

theorem continuous_annihilatedCommutator {f h : G → D} (hf : Continuous f) (hh : Continuous h) :
    Continuous fun g => annihilatedCommutator E (f g) (h g) := by
  have e (g : G) : annihilatedCommutator E (f g) (h g) =
      outerField E (f g) * innerField E (h g) - innerField E (h g) * outerField E (f g) := by
    refine (map_sub (biHom E) _ _).trans ?_
    exact congrArg₂ (· - ·) (map_mul (biHom E) _ _) (map_mul (biHom E) _ _)
  refine Continuous.congr ?_ fun g => (e g).symm
  exact ((continuous_outerField E hf).mul (continuous_innerField E hh)).sub
    ((continuous_innerField E hh).mul (continuous_outerField E hf))

theorem representation_mul_annihilatedSquare (T : D) (f : A.susp.alg.carrier)
    (hT : ∀ a, (π a * (T * T - 1)).val ∈ E.module.hilbert.compactOperators) :
    (squareRepresentation E π f * annihilatedSquare E T).val ∈
      E.suspension.suspension.module.hilbert.compactOperators := by
  have e : squareRepresentation E π f * annihilatedSquare E T =
      biHom E (squareTensor E (mapVanishing
        (((ContinuousLinearMap.mul ℂ D).flip (T * T - 1)).comp (representationCLM E π))
        (show C₀(openCube 1, A.alg.carrier) from f)) (cosineWeight * cosineWeight)) := by
    refine (map_mul (biHom E) (representationSquare E π f) (squareSymbol E T)).symm.trans
      (congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
        BoundedContinuousFunction.ext fun r => ?_))
    change π ((show C₀(openCube 1, A.alg.carrier) from f) s) *
        (innerSymbol E T s r * innerSymbol E T s r -
          (cosineWeight r • 1) * (cosineWeight r • 1)) =
      (cosineWeight r * cosineWeight r) •
        (π ((show C₀(openCube 1, A.alg.carrier) from f) s) * (T * T - 1))
    rw [innerSymbol_apply, smul_mul_smul_comm, smul_mul_smul_comm, one_mul, ← smul_sub,
      mul_smul_comm]
  rw [e]
  exact tensor_mem_compact E _ hT f _

theorem representation_mul_annihilatedCommutator (R T : D) (f : A.susp.alg.carrier)
    (h : ∀ a, (π a * (R * T - T * R)).val ∈ E.module.hilbert.compactOperators) :
    (squareRepresentation E π f * annihilatedCommutator E R T).val ∈
      E.suspension.suspension.module.hilbert.compactOperators := by
  have e : squareRepresentation E π f * annihilatedCommutator E R T =
      biHom E (outerScalar E cosineWeight.toBCF) * biHom E (squareTensor E (mapVanishing
        (((ContinuousLinearMap.mul ℂ D).flip (R * T - T * R)).comp (representationCLM E π))
        (show C₀(openCube 1, A.alg.carrier) from f)) cosineWeight) := by
    refine (map_mul (biHom E) (representationSquare E π f) (commutatorSymbol E R T)).symm.trans
      (Eq.trans (congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
        BoundedContinuousFunction.ext fun r => ?_)) (map_mul (biHom E) _ _))
    change π ((show C₀(openCube 1, A.alg.carrier) from f) s) *
        (outerSymbol E R s r * innerSymbol E T s r -
          innerSymbol E T s r * outerSymbol E R s r) =
      (cosineWeight s • 1) * (cosineWeight r •
        (π ((show C₀(openCube 1, A.alg.carrier) from f) s) * (R * T - T * R)))
    rw [innerSymbol_apply, outerSymbol_apply, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (cosineWeight r), ← smul_sub, mul_smul_comm, smul_mul_assoc, one_mul, smul_smul]
  rw [e]
  exact E.suspension.suspension.module.hilbert.adjointable_mul_mem_compact _
    (tensor_mem_compact E _ h f _)

theorem representation_mul_annihilatedTranslate (T : D) (g : G) (f : A.susp.alg.carrier)
    (h : ∀ a, (π a * (E.module.translate g T - T)).val ∈ E.module.hilbert.compactOperators) :
    (squareRepresentation E π f * annihilatedTranslate E T g).val ∈
      E.suspension.suspension.module.hilbert.compactOperators := by
  have e : squareRepresentation E π f * annihilatedTranslate E T g =
      biHom E (squareTensor E (mapVanishing
        (((ContinuousLinearMap.mul ℂ D).flip (E.module.translate g T - T)).comp
          (representationCLM E π))
        (show C₀(openCube 1, A.alg.carrier) from f)) cosineWeight) := by
    refine (map_mul (biHom E) (representationSquare E π f)
      (innerSymbol E (E.module.translate g T - T))).symm.trans
      (congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
        BoundedContinuousFunction.ext fun r => ?_))
    change π ((show C₀(openCube 1, A.alg.carrier) from f) s) *
        innerSymbol E (E.module.translate g T - T) s r =
      cosineWeight r • (π ((show C₀(openCube 1, A.alg.carrier) from f) s) *
        (E.module.translate g T - T))
    rw [innerSymbol_apply, mul_smul_comm]
  rw [e]
  exact tensor_mem_compact E _ h f _

structure OddProductInput (R T M N : D) : Prop where
  essential : EssentialRepresentation E π
  source : SourceSymmetry (π := π) R
  operator_star : star T = T
  operator_commutator (a : A.alg.carrier) :
    (π a * T - T * π a).val ∈ E.module.hilbert.compactOperators
  operator_square (a : A.alg.carrier) :
    ((T * T - 1) * π a).val ∈ E.module.hilbert.compactOperators
  operator_translate (g : G) (a : A.alg.carrier) :
    ((E.module.translate g T - T) * π a).val ∈ E.module.hilbert.compactOperators
  operator_continuous : Continuous fun g : G => E.module.translate g T
  left_continuous : Continuous fun g : G => E.module.translate g M
  right_continuous : Continuous fun g : G => E.module.translate g N
  left_representation (a : A.alg.carrier) :
    (M * R * π a - π a * (M * R)).val ∈ E.module.hilbert.compactOperators
  right_representation (a : A.alg.carrier) :
    (N * T * π a - π a * (N * T)).val ∈ E.module.hilbert.compactOperators

theorem star_outerField {S : D} (hS : star S = S) : star (outerField E S) = outerField E S := by
  refine (map_star (biHom E) (outerSymbol E S)).symm.trans
    (congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
      BoundedContinuousFunction.ext fun r => ?_))
  change star (outerSymbol E S s r) = outerSymbol E S s r
  rw [outerSymbol_apply, star_smul, cosineWeight_real, hS]

theorem star_innerField {S : D} (hS : star S = S) : star (innerField E S) = innerField E S := by
  refine (map_star (biHom E) (innerSymbol E S)).symm.trans
    (congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
      BoundedContinuousFunction.ext fun r => ?_))
  change star (innerSymbol E S s r) = innerSymbol E S s r
  rw [innerSymbol_apply, star_smul, cosineWeight_real, hS]

theorem representation_mul_mem_compact {S : D} (hS : star S = S) (a : A.alg.carrier)
    (h : (S * π (star a)).val ∈ E.module.hilbert.compactOperators) :
    (π a * S).val ∈ E.module.hilbert.compactOperators := by
  have e : π a * S = star (S * π (star a)) := by
    rw [star_mul, hS, map_star, star_star]
  rw [e]
  exact KK.Uniqueness.star_val_mem_compact E.module.hilbert h

end Bost.Asymptotic
