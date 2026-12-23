module

public import Bost.Amenable.Asymptotic.OddProductRelations
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction CStarAlgebra

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G} (E : HilbertObj B)
  (π : A.alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable)

local instance oddPositivityCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "D" => E.module.hilbert.adjointable
local notation "W" => E.suspension.suspension.module.hilbert.adjointable

def outerCosine : W := biHom E (outerScalar E cosineWeight.toBCF)

def innerCosine : W := biHom E (innerScalar E cosineWeight.toBCF)

def innerPlain (S : D) : W := biHom E (innerSymbol E S)

theorem outerSine_star : star (outerSine E) = outerSine E := by
  refine (map_star (biHom E) (outerScalar E sineWeight)).symm.trans
    (congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
      BoundedContinuousFunction.ext fun _ => ?_))
  change star (sineWeight s • (1 : D)) = sineWeight s • 1
  rw [star_smul, star_one, sineWeight_real]

theorem innerSine_star : star (innerSine E) = innerSine E := by
  refine (map_star (biHom E) (innerScalar E sineWeight)).symm.trans
    (congrArg (biHom E) (BoundedContinuousFunction.ext fun _ =>
      BoundedContinuousFunction.ext fun r => ?_))
  change star (sineWeight r • (1 : D)) = sineWeight r • 1
  rw [star_smul, star_one, sineWeight_real]

theorem doubleField_sub (S S' : D) :
    doubleField E S - doubleField E S' = doubleField E (S - S') := by
  refine (map_sub (biHom E) _ _).symm.trans
    (congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
      BoundedContinuousFunction.ext fun r => ?_))
  change (outerScalar E cosineWeight.toBCF * innerSymbol E S) s r -
    (outerScalar E cosineWeight.toBCF * innerSymbol E S') s r =
      (outerScalar E cosineWeight.toBCF * innerSymbol E (S - S')) s r
  rw [doubleField_apply, doubleField_apply, doubleField_apply, smul_sub]

theorem outerField_sub (S S' : D) :
    outerField E S - outerField E S' = outerField E (S - S') := by
  refine (map_sub (biHom E) _ _).symm.trans
    (congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
      BoundedContinuousFunction.ext fun r => ?_))
  change outerSymbol E S s r - outerSymbol E S' s r = outerSymbol E (S - S') s r
  rw [outerSymbol_apply, outerSymbol_apply, outerSymbol_apply, smul_sub]

theorem innerField_sub (S S' : D) :
    innerField E S - innerField E S' = innerField E (S - S') := by
  refine (map_sub (biHom E) _ _).symm.trans
    (congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
      BoundedContinuousFunction.ext fun r => ?_))
  change innerSymbol E S s r - innerSymbol E S' s r = innerSymbol E (S - S') s r
  rw [innerSymbol_apply, innerSymbol_apply, innerSymbol_apply, smul_sub]

theorem outerField_representation (a : A.alg.carrier) :
    ∃ f : A.susp.alg.carrier, outerField E (π a) = squareRepresentation E π f := by
  let g := mapVanishing ((ContinuousLinearMap.id ℂ ℂ).smulRight a) cosineWeight
  refine ⟨show A.susp.alg.carrier from g, ?_⟩
  change _ = biHom E (representationSquare E π (show A.susp.alg.carrier from g))
  refine congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
    BoundedContinuousFunction.ext fun r => ?_)
  change outerSymbol E (π a) s r = π (cosineWeight s • a)
  rw [outerSymbol_apply, map_smul]

def cycleCoefficient (α β : W) (R T : D) : Fin 4 → W :=
  ![(2⁻¹ : ℂ) • (α * outerField E R + outerField E R * α), α * outerSine E,
    (2⁻¹ : ℂ) • (β * innerField E T + innerField E T * β), β * innerSine E]

def liftCoefficient (R : D) : Fin 4 → W := ![outerField E R, outerSine E, 0, 0]

def targetCoefficient (F : D) : Fin 4 → W :=
  ![doubleField E ((2⁻¹ : ℂ) • (F + star F)), outerSine E,
    doubleField E ((-(Complex.I * 2⁻¹) : ℂ) • (F - star F)), outerCosine E * innerSine E]

theorem anticommutator_first_identity (R M : D) :
    outerField E R * doubleField E (M * R) + doubleField E (M * R) * outerField E R -
      (outerCosine E * outerCosine E * innerPlain E M +
        outerCosine E * outerCosine E * innerPlain E M) =
      outerCosine E * doubleField E (R * (M * R) + M * R * R - 2 • M) := by
  simp only [outerField, doubleField, outerCosine, innerPlain, ← map_mul, ← map_add, ← map_sub]
  refine congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
    BoundedContinuousFunction.ext fun r => ?_)
  change outerSymbol E R s r * (outerScalar E cosineWeight.toBCF * innerSymbol E (M * R)) s r +
      (outerScalar E cosineWeight.toBCF * innerSymbol E (M * R)) s r * outerSymbol E R s r -
      ((cosineWeight s • (1 : D)) * (cosineWeight s • 1) * innerSymbol E M s r +
        (cosineWeight s • (1 : D)) * (cosineWeight s • 1) * innerSymbol E M s r) =
    (cosineWeight s • (1 : D)) * (outerScalar E cosineWeight.toBCF *
      innerSymbol E (R * (M * R) + M * R * R - 2 • M)) s r
  simp only [outerSymbol_apply, doubleField_apply, innerSymbol_apply, smul_mul_assoc,
    mul_smul_comm, one_mul, smul_smul]
  module

theorem anticommutator_second_identity (T N : D) :
    innerField E T * doubleField E (N * T) + doubleField E (N * T) * innerField E T -
      (outerCosine E * innerCosine E * innerPlain E N +
        outerCosine E * innerCosine E * innerPlain E N) =
      innerCosine E * doubleField E (T * (N * T) + N * T * T - 2 • N) := by
  simp only [innerField, doubleField, outerCosine, innerCosine, innerPlain, ← map_mul, ← map_add,
    ← map_sub]
  refine congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
    BoundedContinuousFunction.ext fun r => ?_)
  change innerSymbol E T s r * (outerScalar E cosineWeight.toBCF * innerSymbol E (N * T)) s r +
      (outerScalar E cosineWeight.toBCF * innerSymbol E (N * T)) s r * innerSymbol E T s r -
      ((cosineWeight s • (1 : D)) * (cosineWeight r • 1) * innerSymbol E N s r +
        (cosineWeight s • (1 : D)) * (cosineWeight r • 1) * innerSymbol E N s r) =
    (cosineWeight r • (1 : D)) * (outerScalar E cosineWeight.toBCF *
      innerSymbol E (T * (N * T) + N * T * T - 2 • N)) s r
  simp only [doubleField_apply, innerSymbol_apply, smul_mul_assoc, mul_smul_comm, one_mul,
    smul_smul]
  module

theorem commutator_first_identity (R T N : D) :
    outerField E R * doubleField E (N * T) - doubleField E (N * T) * outerField E R =
      outerCosine E * doubleField E (R * (N * T) - N * T * R) := by
  simp only [outerField, doubleField, outerCosine, ← map_mul, ← map_sub]
  refine congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
    BoundedContinuousFunction.ext fun r => ?_)
  change outerSymbol E R s r * (outerScalar E cosineWeight.toBCF * innerSymbol E (N * T)) s r -
      (outerScalar E cosineWeight.toBCF * innerSymbol E (N * T)) s r * outerSymbol E R s r =
    (cosineWeight s • (1 : D)) * (outerScalar E cosineWeight.toBCF *
      innerSymbol E (R * (N * T) - N * T * R)) s r
  simp only [outerSymbol_apply, doubleField_apply, smul_mul_assoc, mul_smul_comm, one_mul,
    smul_smul]
  module

theorem commutator_second_identity (R T M : D) :
    innerField E T * doubleField E (M * R) - doubleField E (M * R) * innerField E T -
      (innerField E T * outerField E R - outerField E R * innerField E T) * innerPlain E M =
      innerCosine E * doubleField E (T * (M * R) - M * R * T - (T * R - R * T) * M) := by
  simp only [innerField, outerField, doubleField, innerCosine, innerPlain, ← map_mul, ← map_sub]
  refine congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
    BoundedContinuousFunction.ext fun r => ?_)
  change innerSymbol E T s r * (outerScalar E cosineWeight.toBCF * innerSymbol E (M * R)) s r -
      (outerScalar E cosineWeight.toBCF * innerSymbol E (M * R)) s r * innerSymbol E T s r -
      (innerSymbol E T s r * outerSymbol E R s r - outerSymbol E R s r * innerSymbol E T s r) *
        innerSymbol E M s r =
    (cosineWeight r • (1 : D)) * (outerScalar E cosineWeight.toBCF *
      innerSymbol E (T * (M * R) - M * R * T - (T * R - R * T) * M)) s r
  simp only [outerSymbol_apply, doubleField_apply, innerSymbol_apply, smul_mul_assoc,
    mul_smul_comm, one_mul, smul_smul, sub_mul]
  module

end Bost.Asymptotic
