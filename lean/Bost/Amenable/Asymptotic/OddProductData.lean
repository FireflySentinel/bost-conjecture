module

public import Bost.Amenable.Asymptotic.OddProductFields
public import Bost.Amenable.Asymptotic.OddProductSource
public import Bost.Amenable.Asymptotic.OddProductWeights

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G} (E : HilbertObj B)
  (π : A.alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable)

local instance oddDataCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "D" => E.module.hilbert.adjointable
local notation "W" => E.suspension.suspension.module.hilbert.adjointable

def representationCLM : A.alg.carrier →L[ℂ] E.module.hilbert.adjointable :=
  ({ toFun := π
     map_add' := map_add π
     map_smul' := map_smul π } : A.alg.carrier →ₗ[ℂ] E.module.hilbert.adjointable).mkContinuous 1 fun a =>
    (NonUnitalStarAlgHom.norm_apply_le π a).trans_eq (one_mul _).symm

def mapVanishing {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℂ X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module ℂ Y] (L : X →L[ℂ] Y) (f : C₀(openCube 1, X)) :
    C₀(openCube 1, Y) :=
  ⟨⟨fun s => L (f s), L.continuous.comp f.continuous⟩,
    (show Tendsto L (𝓝 0) (𝓝 0) by simpa only [map_zero] using L.continuous.tendsto 0).comp
      f.zero_at_infty'⟩

def representationSquare (f : A.susp.alg.carrier) : SquareField E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s => BoundedContinuousFunction.const (openCube 1)
      (π ((show C₀(openCube 1, A.alg.carrier) from f) s)))
    (by
      have h : Continuous fun T : D => BoundedContinuousFunction.const (openCube 1) T :=
        (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
          rw [NNReal.coe_one, one_mul]
          exact (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun _ => le_rfl).continuous
      exact h.comp ((representationCLM E π).continuous.comp
        (show C₀(openCube 1, A.alg.carrier) from f).continuous))
    ‖(show C₀(openCube 1, A.alg.carrier) from f)‖ fun s =>
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun _ =>
      (NonUnitalStarAlgHom.norm_apply_le π _).trans
        ((show C₀(openCube 1, A.alg.carrier) from f).toBCF.norm_coe_le_norm s)

theorem representationSquare_apply (f : A.susp.alg.carrier) (s r : openCube 1) :
    representationSquare E π f s r = π ((show C₀(openCube 1, A.alg.carrier) from f) s) := rfl

def representationSquareHom : A.susp.alg.carrier →⋆ₙₐ[ℂ] SquareField E where
  toFun := representationSquare E π
  map_smul' c f := BoundedContinuousFunction.ext fun s => BoundedContinuousFunction.ext fun _ =>
    map_smul π c ((show C₀(openCube 1, A.alg.carrier) from f) s)
  map_zero' := BoundedContinuousFunction.ext fun _ => BoundedContinuousFunction.ext fun _ =>
    map_zero π
  map_add' f g := BoundedContinuousFunction.ext fun s => BoundedContinuousFunction.ext fun _ =>
    map_add π ((show C₀(openCube 1, A.alg.carrier) from f) s)
      ((show C₀(openCube 1, A.alg.carrier) from g) s)
  map_mul' f g := BoundedContinuousFunction.ext fun s => BoundedContinuousFunction.ext fun _ =>
    map_mul π ((show C₀(openCube 1, A.alg.carrier) from f) s)
      ((show C₀(openCube 1, A.alg.carrier) from g) s)
  map_star' f := BoundedContinuousFunction.ext fun s => BoundedContinuousFunction.ext fun _ =>
    map_star π ((show C₀(openCube 1, A.alg.carrier) from f) s)

def squareRepresentation : A.susp.alg.carrier →⋆ₙₐ[ℂ] W :=
  (NonUnitalStarAlgHom.ofClass (biHom E)).comp (representationSquareHom E π)

theorem squareRepresentation_apply (f : A.susp.alg.carrier) :
    squareRepresentation E π f = biHom E (representationSquare E π f) := rfl

def outerSymbol (S : D) : SquareField E :=
  outerScalar E cosineWeight.toBCF * squareConstant E S

def innerSymbol (S : D) : SquareField E :=
  innerScalar E cosineWeight.toBCF * squareConstant E S

def outerField (S : D) : W := biHom E (outerSymbol E S)

def innerField (S : D) : W := biHom E (innerSymbol E S)

def doubleField (S : D) : W :=
  biHom E (outerScalar E cosineWeight.toBCF * innerSymbol E S)

def outerSine : W := biHom E (outerScalar E sineWeight)

def innerSine : W := biHom E (innerScalar E sineWeight)

theorem outerSymbol_apply (S : D) (s r : openCube 1) :
    outerSymbol E S s r = cosineWeight s • S := by
  change (cosineWeight s • (1 : D)) * S = _
  rw [smul_mul_assoc, one_mul]

theorem innerSymbol_apply (S : D) (s r : openCube 1) :
    innerSymbol E S s r = cosineWeight r • S := by
  change (cosineWeight r • (1 : D)) * S = _
  rw [smul_mul_assoc, one_mul]

theorem translateSquare_mul (g : G) (U V : SquareField E) :
    translateSquare E g (U * V) = translateSquare E g U * translateSquare E g V :=
  BoundedContinuousFunction.ext fun s => BoundedContinuousFunction.ext fun r =>
    map_mul (multiplierAction E.module g) (U s r) (V s r)

theorem translateSquare_outerScalar (g : G) (f : openCube 1 →ᵇ ℂ) :
    translateSquare E g (outerScalar E f) = outerScalar E f :=
  BoundedContinuousFunction.ext fun s => BoundedContinuousFunction.ext fun _ => by
    change multiplierAction E.module g (f s • 1) = f s • 1
    rw [(multiplierAction E.module).smul_toMonoidHom, map_one]

theorem translateSquare_innerScalar (g : G) (f : openCube 1 →ᵇ ℂ) :
    translateSquare E g (innerScalar E f) = innerScalar E f :=
  BoundedContinuousFunction.ext fun _ => BoundedContinuousFunction.ext fun r => by
    change multiplierAction E.module g (f r • 1) = f r • 1
    rw [(multiplierAction E.module).smul_toMonoidHom, map_one]

theorem translateSquare_squareConstant (g : G) (S : D) :
    translateSquare E g (squareConstant E S) = squareConstant E (E.module.translate g S) := rfl

theorem continuous_squareConstant : Continuous fun S : D => squareConstant E S :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
    rw [NNReal.coe_one, one_mul]
    exact (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun _ =>
      (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun _ => le_rfl).continuous

theorem translate_outerField (g : G) (S : D) :
    E.suspension.suspension.module.translate g (outerField E S) =
      outerField E (E.module.translate g S) := by
  rw [outerField, translate_biHom, outerSymbol, translateSquare_mul, translateSquare_outerScalar,
    translateSquare_squareConstant]
  rfl

theorem translate_innerField (g : G) (S : D) :
    E.suspension.suspension.module.translate g (innerField E S) =
      innerField E (E.module.translate g S) := by
  rw [innerField, translate_biHom, innerSymbol, translateSquare_mul, translateSquare_innerScalar,
    translateSquare_squareConstant]
  rfl

theorem translate_doubleField (g : G) (S : D) :
    E.suspension.suspension.module.translate g (doubleField E S) =
      doubleField E (E.module.translate g S) := by
  rw [doubleField, translate_biHom, innerSymbol, translateSquare_mul, translateSquare_mul,
    translateSquare_outerScalar, translateSquare_innerScalar, translateSquare_squareConstant]
  rfl

theorem continuous_outerField {f : G → D} (hf : Continuous f) :
    Continuous fun g => outerField E (f g) := by
  have e (g : G) : outerField E (f g) =
      biHom E (outerScalar E cosineWeight.toBCF) * biHom E (squareConstant E (f g)) :=
    map_mul (biHom E) _ _
  simp only [e]
  exact continuous_const.mul
    ((continuous_biHom E).comp ((continuous_squareConstant E).comp hf))

theorem continuous_innerField {f : G → D} (hf : Continuous f) :
    Continuous fun g => innerField E (f g) := by
  have e (g : G) : innerField E (f g) =
      biHom E (innerScalar E cosineWeight.toBCF) * biHom E (squareConstant E (f g)) :=
    map_mul (biHom E) _ _
  simp only [e]
  exact continuous_const.mul
    ((continuous_biHom E).comp ((continuous_squareConstant E).comp hf))

theorem continuous_doubleField {f : G → D} (hf : Continuous f) :
    Continuous fun g => doubleField E (f g) := by
  have e (g : G) : doubleField E (f g) =
      biHom E (outerScalar E cosineWeight.toBCF) * innerField E (f g) := by
    rw [doubleField, innerField, map_mul]
  simp only [e]
  exact continuous_const.mul (continuous_innerField E hf)

theorem translate_squareRepresentation
    (hπ : ∀ (g : G) (a : A.alg.carrier), E.module.translate g (π a) = π (A.alg.action g a))
    (g : G) (f : A.susp.alg.carrier) :
    E.suspension.suspension.module.translate g (squareRepresentation E π f) =
      squareRepresentation E π (A.susp.alg.action g f) := by
  rw [squareRepresentation_apply, translate_biHom, squareRepresentation_apply]
  refine congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
    BoundedContinuousFunction.ext fun r => ?_)
  exact hπ g ((show C₀(openCube 1, A.alg.carrier) from f) s)

theorem outerField_mul_representation (S : D) (ρ : A.alg.carrier →L[ℂ] A.alg.carrier)
    (hρ : ∀ a, S * π a = π (ρ a)) (f : A.susp.alg.carrier) :
    ∃ f' : A.susp.alg.carrier,
      outerField E S * squareRepresentation E π f = squareRepresentation E π f' := by
  let g := mapVanishing ρ (show C₀(openCube 1, A.alg.carrier) from f)
  have hg : Tendsto (fun s => cosineWeight s • g s) (cocompact (openCube 1)) (𝓝 0) := by
    refine squeeze_zero_norm (fun s => ?_) (tendsto_norm_zero.comp g.zero_at_infty')
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_cosineWeight_le s)
  let f' : C₀(openCube 1, A.alg.carrier) :=
    ⟨⟨fun s => cosineWeight s • g s, cosineWeight.continuous.smul g.continuous⟩, hg⟩
  refine ⟨f', ?_⟩
  simp only [outerField, squareRepresentation_apply]
  rw [← map_mul]
  refine congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
    BoundedContinuousFunction.ext fun r => ?_)
  change outerSymbol E S s r * π ((show C₀(openCube 1, A.alg.carrier) from f) s) = π (f' s)
  rw [outerSymbol_apply, smul_mul_assoc, hρ]
  exact (map_smul π (cosineWeight s) _).symm

theorem biHom_outerSine_mul_representation (f : A.susp.alg.carrier) :
    ∃ f' : A.susp.alg.carrier,
      outerSine E * squareRepresentation E π f = squareRepresentation E π f' := by
  let g : C₀(openCube 1, A.alg.carrier) := show C₀(openCube 1, A.alg.carrier) from f
  have hg : Tendsto (fun s => sineWeight s • g s) (cocompact (openCube 1)) (𝓝 0) := by
    refine squeeze_zero_norm (fun s => ?_)
      (by simpa only [mul_zero] using
        (tendsto_norm_zero.comp g.zero_at_infty').const_mul ‖sineWeight‖)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (sineWeight.norm_coe_le_norm s) (norm_nonneg _)
  let f' : C₀(openCube 1, A.alg.carrier) :=
    ⟨⟨fun s => sineWeight s • g s, sineWeight.continuous.smul g.continuous⟩, hg⟩
  refine ⟨f', ?_⟩
  simp only [outerSine, squareRepresentation_apply]
  rw [← map_mul]
  refine congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
    BoundedContinuousFunction.ext fun r => ?_)
  change (sineWeight s • (1 : D)) * π (g s) = π (f' s)
  rw [smul_mul_assoc, one_mul]
  exact (map_smul π (sineWeight s) _).symm

theorem tensor_mem_compact (V : A.alg.carrier →L[ℂ] D)
    (hV : ∀ a, (V a).val ∈ E.module.hilbert.compactOperators) (f : A.susp.alg.carrier)
    (w : C₀(openCube 1, ℂ)) :
    (biHom E (squareTensor E (mapVanishing V (show C₀(openCube 1, A.alg.carrier) from f)) w)).val ∈
      E.suspension.suspension.module.hilbert.compactOperators :=
  biHom_squareTensor_mem E _ w fun s => hV ((show C₀(openCube 1, A.alg.carrier) from f) s)

theorem commutator_mem_compact (S : D)
    (hS : ∀ a, (S * π a - π a * S).val ∈ E.module.hilbert.compactOperators)
    (f : A.susp.alg.carrier) :
    (innerField E S * squareRepresentation E π f -
      squareRepresentation E π f * innerField E S).val ∈
        E.suspension.suspension.module.hilbert.compactOperators := by
  let V : A.alg.carrier →L[ℂ] D :=
    (ContinuousLinearMap.mul ℂ D S).comp (representationCLM E π) -
      ((ContinuousLinearMap.mul ℂ D).flip S).comp (representationCLM E π)
  have h : innerField E S * squareRepresentation E π f -
      squareRepresentation E π f * innerField E S =
        biHom E (squareTensor E
          (mapVanishing V (show C₀(openCube 1, A.alg.carrier) from f)) cosineWeight) := by
    simp only [innerField, squareRepresentation_apply]
    rw [← map_mul, ← map_mul, ← map_sub]
    refine congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
      BoundedContinuousFunction.ext fun r => ?_)
    change innerSymbol E S s r * π ((show C₀(openCube 1, A.alg.carrier) from f) s) -
      π ((show C₀(openCube 1, A.alg.carrier) from f) s) * innerSymbol E S s r =
        cosineWeight r • (S * π ((show C₀(openCube 1, A.alg.carrier) from f) s) -
          π ((show C₀(openCube 1, A.alg.carrier) from f) s) * S)
    rw [innerSymbol_apply, smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [h]
  exact tensor_mem_compact E V hS f cosineWeight

theorem mul_commutator_of_commute {R : Type*} [Ring R] (c i p : R) (h : p * c = c * p) :
    c * i * p - p * (c * i) = c * (i * p - p * i) := by
  rw [mul_sub, mul_assoc, ← mul_assoc p, h, mul_assoc]

theorem doubleField_commutator_mem_compact (S : D)
    (hS : ∀ a, (S * π a - π a * S).val ∈ E.module.hilbert.compactOperators)
    (f : A.susp.alg.carrier) :
    (doubleField E S * squareRepresentation E π f -
      squareRepresentation E π f * doubleField E S).val ∈
        E.suspension.suspension.module.hilbert.compactOperators := by
  have hd : doubleField E S = biHom E (outerScalar E cosineWeight.toBCF) * innerField E S := by
    rw [doubleField, innerField, map_mul]
  have hc : squareRepresentation E π f * biHom E (outerScalar E cosineWeight.toBCF) =
      biHom E (outerScalar E cosineWeight.toBCF) * squareRepresentation E π f := by
    simp only [squareRepresentation_apply]
    rw [← map_mul, ← map_mul]
    refine congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
      BoundedContinuousFunction.ext fun r => ?_)
    change π ((show C₀(openCube 1, A.alg.carrier) from f) s) * (cosineWeight s • 1) =
      (cosineWeight s • 1) * π ((show C₀(openCube 1, A.alg.carrier) from f) s)
    rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  rw [hd, mul_commutator_of_commute _ _ _ hc]
  exact E.suspension.suspension.module.hilbert.adjointable_mul_mem_compact _
    (commutator_mem_compact E π S hS f)

end Bost.Asymptotic
