module

public import Bost.KK.RealTensor.Object
public import Bost.KK.ScalarIndex.Object

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.KK.RealTensor

open Analytic Statement ScalarIndex Existence

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (A : Obj.{u} ℝ G)

abbrev realUnit : Obj.{u} ℝ PUnit.{1} := scalarObj.{u,0} ℝ PUnit.{1}

abbrev realOne : (realUnit.{u}).alg.carrier := ULift.up 1

theorem realOne_smul (r : (realUnit.{u}).alg.carrier) :
    r = (show ℝ from ULift.down r) • realOne := ULift.down_injective (mul_one _).symm

theorem norm_tmul_one (a : A.alg.carrier) :
    ‖(tmul realOne a : Product (realUnit.{u}) A)‖ = ‖a‖ := by
  refine le_antisymm ?_ ?_
  · have h : ‖(tmul realOne a : Product (realUnit.{u}) A)‖ ≤
        ‖realOne.{u}‖ * ‖a‖ :=
      lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        fun i => (choice i).norm_elementary_le realOne a
    have h₁ : ‖realOne.{u}‖ = 1 := by
      change ‖(1 : ℝ)‖ = 1
      exact norm_one
    rwa [h₁, one_mul] at h
  · let R : RealForm A.alg.carrier (Cx A.alg.carrier) := RealComplexification.realForm
    let C := Unitization ℂ (Cx A.alg.carrier)
    let inr : Cx A.alg.carrier →⋆ₙₐ[ℂ] C := Unitization.inrNonUnitalStarAlgHom ℂ _
    let π : (realUnit.{u}).alg.carrier →⋆ₙₐ[ℝ] C :=
      { toFun := fun r => algebraMap ℝ C (show ℝ from ULift.down r)
        map_smul' := fun s r => by
          change algebraMap ℝ C (s * (show ℝ from ULift.down r)) =
            s • algebraMap ℝ C (show ℝ from ULift.down r)
          rw [map_mul, Algebra.smul_def]
        map_zero' := map_zero (algebraMap ℝ C)
        map_add' := fun r s => map_add (algebraMap ℝ C) _ _
        map_mul' := fun r s => map_mul (algebraMap ℝ C) _ _
        map_star' := fun r => by
          change algebraMap ℝ C (star (show ℝ from ULift.down r)) =
            star (algebraMap ℝ C (show ℝ from ULift.down r))
          exact (congrArg (algebraMap ℝ C) (star_trivial _)).trans
            ((IsSelfAdjoint.algebraMap C (IsSelfAdjoint.all (R := ℝ) _)).star_eq).symm }
    let ρ : A.alg.carrier →⋆ₙₐ[ℝ] C :=
      { toFun := fun a => inr (R.ι a)
        map_smul' := fun s a => by
          change inr (R.ι (s • a)) = s • inr (R.ι a)
          rw [map_smul R.ι]
          exact Unitization.inr_smul ℂ s (R.ι a)
        map_zero' := by rw [map_zero, map_zero]
        map_add' := fun a b => by rw [map_add, map_add]
        map_mul' := fun a b => by rw [map_mul, map_mul]
        map_star' := fun a => by rw [map_star, map_star] }
    let p : Pair (realUnit.{u}).alg.carrier A.alg.carrier :=
      { C := C
        left := π
        right := ρ
        commute := fun r a => Algebra.commutes (show ℝ from ULift.down r) (inr (R.ι a)) }
    have h := norm_eval_le p (realOne ⊗ₜ a)
    have h₁ : p.eval (realOne ⊗ₜ a) = inr (R.ι a) := by
      change algebraMap ℝ C 1 * inr (R.ι a) = inr (R.ι a)
      rw [map_one, one_mul]
    rw [h₁] at h
    have h₂ : ‖inr (R.ι a)‖ = ‖a‖ := (Unitization.norm_inr (R.ι a)).trans (R.norm_ι a)
    exact h₂.symm.trans_le h

def unitInclusion : A.alg.carrier →⋆ₙₐ[ℝ] Product (realUnit.{u}) A where
  toFun a := tmul realOne a
  map_smul' r a := by
    change tens _ _ (realOne ⊗ₜ (r • a)) = r • tens _ _ (realOne ⊗ₜ a)
    rw [TensorProduct.tmul_smul, map_smul]
  map_zero' := by
    change tens _ _ (realOne ⊗ₜ (0 : A.alg.carrier)) = 0
    rw [TensorProduct.tmul_zero, map_zero]
  map_add' a b := by
    change tens _ _ (realOne ⊗ₜ (a + b)) = tens _ _ (realOne ⊗ₜ a) + tens _ _ (realOne ⊗ₜ b)
    rw [TensorProduct.tmul_add, map_add]
  map_mul' a b := by
    change tmul realOne (a * b) = tmul realOne a * tmul realOne b
    rw [tmul_mul]
    exact congrArg (fun r => tmul r (a * b)) (ULift.down_injective (mul_one (1 : ℝ)).symm)
  map_star' a := by
    change tmul realOne (star a) = star (tmul realOne a)
    rw [star_tmul]
    exact congrArg (fun r => tmul r (star a)) (ULift.down_injective (star_one ℝ).symm)

theorem unitInclusion_bijective : Function.Bijective (unitInclusion A) := by
  have h : Isometry (unitInclusion A) :=
    AddMonoidHomClass.isometry_of_norm (unitInclusion A) (norm_tmul_one A)
  refine ⟨h.injective, fun z => ?_⟩
  refine denseRange_tens.induction_on (p := fun z => z ∈ Set.range (unitInclusion A)) z
    h.isClosedEmbedding.isClosed_range fun t => ?_
  induction t with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  | tmul r a =>
    refine ⟨(show ℝ from ULift.down r) • a, ?_⟩
    change tens _ _ (realOne ⊗ₜ ((show ℝ from ULift.down r) • a)) = tens _ _ (r ⊗ₜ a)
    conv_rhs => rw [realOne_smul r]
    rw [TensorProduct.smul_tmul]

def unitHom : EquivHom A (object (realUnit.{u}) A) where
  toHom := unitInclusion A
  equivariant g a := (actionMap_tmul (realUnit.{u}) A g realOne a).symm

theorem unitHom_bijective : Function.Bijective (unitHom A).toHom := unitInclusion_bijective A

end Bost.KK.RealTensor
