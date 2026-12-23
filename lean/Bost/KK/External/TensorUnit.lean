module

public import Bost.KK.External.TensorAlgebra
public import OAI.Analysis.WeakInfiniteness.FaithfulRepresentation
public import OAI.Analysis.WeakInfiniteness.ULiftCStar

@[expose] public section

noncomputable section
open OAI.WeakPureInfiniteness
open scoped TensorProduct

namespace Bost.KK.External


universe u

variable (D : Type u) [NonUnitalCStarAlgebra D]

abbrev CUnit := ULift.{u} ℂ

def scalarRepresentation (H : ComplexHilbert.{u}) : CUnit.{u} →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  (StarAlgHom.ofId ℂ (H →L[ℂ] H)).toNonUnitalStarAlgHom.comp
    (uliftStarAlgEquiv (A := ℂ)).toNonUnitalStarAlgHom

def unitElementary : D →⋆ₙₐ[ℂ] MinimalTensor CUnit.{u} D where
  toFun d := minimalElementary 1 d
  map_zero' := Subtype.ext (spatialElementary_zero_right 1)
  map_add' a b := Subtype.ext (spatialElementary_add_right 1 a b)
  map_mul' a b := Subtype.ext (by
    change spatialElementary (1 : CUnit.{u}) (a*b) = spatialElementary 1 a * spatialElementary 1 b
    simpa only [one_mul] using spatialElementary_mul (1 : CUnit.{u}) 1 a b)
  map_smul' r a := Subtype.ext (spatialElementary_smul_right r 1 a)
  map_star' a := Subtype.ext (by
    change spatialElementary (1 : CUnit.{u}) (star a) = star (spatialElementary 1 a)
    simpa only [star_one] using spatialElementary_star (1 : CUnit.{u}) a)

theorem unitElementary_injective : Function.Injective (unitElementary D) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro d hd
  by_contra hn
  obtain ⟨H, π, hπ⟩ := exists_faithful_representation D
  have hπd : π d ≠ 0 := fun h => hn (hπ (h.trans (map_zero _).symm))
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H, π d ξ ≠ 0 := by
    by_contra! h
    exact hπd (ContinuousLinearMap.ext fun x => h x)
  have hξn : ξ ≠ 0 := fun h => hξ (h ▸ map_zero (π d))
  let ρ : SpatialRepresentation CUnit.{u} D :=
    { left := H, right := H, leftRep := scalarRepresentation H, rightRep := π }
  have he := congrArg (fun x : MinimalTensor CUnit.{u} D => x.val ρ) hd
  change (TensorProduct.mapL (scalarRepresentation H 1) (π d)).completion = 0 at he
  have he' := congrArg (fun T : ρ.space →L[ℂ] ρ.space => T ((ξ ⊗ₜ ξ : H ⊗[ℂ] H) : ρ.space)) he
  rw [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul] at he'
  have hn' : ‖((scalarRepresentation H 1) ξ ⊗ₜ π d ξ : H ⊗[ℂ] H)‖ = 0 := by
    have hh := congrArg norm he'
    simpa only [zero_apply, norm_zero, UniformSpace.Completion.norm_coe] using hh
  have h1 : scalarRepresentation H 1 = 1 := by
    change algebraMap ℂ (H →L[ℂ] H) 1 = 1
    rw [map_one]
  rw [h1, TensorProduct.norm_tmul] at hn'
  change ‖ξ‖ * ‖π d ξ‖ = 0 at hn'
  exact hξ (norm_eq_zero.mp ((mul_eq_zero.mp hn').resolve_left (norm_ne_zero_iff.mpr hξn)))

theorem unitElementary_scalar (z : CUnit.{u}) (d : D) :
    minimalElementary z d = unitElementary D (z.down • d) := by
  apply Subtype.ext
  have hz : z.down • (1 : CUnit.{u}) = z := by apply ULift.down_injective; simp
  change spatialElementary z d = spatialElementary 1 (z.down • d)
  calc
    _ = spatialElementary (z.down • (1 : CUnit.{u})) d := congrArg (fun a => spatialElementary a d) hz.symm
    _ = _ := by rw [spatialElementary_smul_left, spatialElementary_smul_right]

theorem unitElementary_surjective : Function.Surjective (unitElementary D) := by
  let F := unitElementary D
  have hr : IsClosed (Set.range F) := nonUnitalStarHom_isClosed_range F
  have hspan : Submodule.span ℂ (Set.range fun p : CUnit.{u} × D => minimalElementary p.1 p.2) ≤
      LinearMap.range (F : D →ₗ[ℂ] MinimalTensor CUnit.{u} D) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨z,d⟩,rfl⟩
    exact ⟨z.down • d, (unitElementary_scalar D z d).symm⟩
  intro z
  have hz := dense_minimalElementary (A := CUnit.{u}) (D := D) z
  exact hr.closure_subset_iff.mpr hspan hz

instance : TopologicalSpace.SeparableSpace CUnit.{u} :=
  (Homeomorph.ulift.symm : ℂ ≃ₜ CUnit.{u}).surjective.denseRange.separableSpace
    (Homeomorph.ulift.symm : ℂ ≃ₜ CUnit.{u}).continuous

variable [TopologicalSpace.SeparableSpace D]

def unitTensorHom : D →⋆ₙₐ[ℂ] Tensor CUnit.{u} D := shrinkUp.comp (unitElementary D)

theorem unitTensorHom_bijective : Function.Bijective (unitTensorHom D) :=
  shrinkEquiv.symm.bijective.comp ⟨unitElementary_injective D, unitElementary_surjective D⟩

def unitEquiv : D ≃ Tensor CUnit.{u} D := Equiv.ofBijective _ (unitTensorHom_bijective D)

def unitTensorInverse : Tensor CUnit.{u} D →⋆ₙₐ[ℂ] D where
  toFun := (unitEquiv D).symm
  map_zero' := (unitEquiv D).injective (by
    rw [Equiv.apply_symm_apply]
    exact (map_zero (unitTensorHom D)).symm)
  map_add' x y := (unitEquiv D).injective (by
    rw [Equiv.apply_symm_apply]
    change x+y = unitTensorHom D ((unitEquiv D).symm x + (unitEquiv D).symm y)
    rw [map_add]
    exact congrArg₂ (·+·) ((unitEquiv D).apply_symm_apply x).symm ((unitEquiv D).apply_symm_apply y).symm)
  map_mul' x y := (unitEquiv D).injective (by
    rw [Equiv.apply_symm_apply]
    change x*y = unitTensorHom D ((unitEquiv D).symm x * (unitEquiv D).symm y)
    rw [map_mul]
    exact congrArg₂ (·*·) ((unitEquiv D).apply_symm_apply x).symm ((unitEquiv D).apply_symm_apply y).symm)
  map_star' x := (unitEquiv D).injective (by
    rw [Equiv.apply_symm_apply]
    change star x = unitTensorHom D (star ((unitEquiv D).symm x))
    rw [map_star]
    exact congrArg star ((unitEquiv D).apply_symm_apply x).symm)
  map_smul' r x := (unitEquiv D).injective (by
    rw [Equiv.apply_symm_apply]
    change r • x = unitTensorHom D (r • (unitEquiv D).symm x)
    rw [map_smul]
    exact congrArg (r • ·) ((unitEquiv D).apply_symm_apply x).symm)

variable {G : Type*} [Group G] [TopologicalSpace G] (δ : IsometricAction ℂ G D) [δ.PreservesStar]

instance unitActionStar : (IsometricAction.trivial : IsometricAction ℂ G CUnit.{u}).PreservesStar :=
  ⟨fun _ _ => rfl⟩

omit [TopologicalSpace G] in
theorem unitTensorHom_equivariant (g : G) (x : D) :
    unitTensorHom D (δ g x) = tensorAction IsometricAction.trivial δ g (unitTensorHom D x) :=
  shrinkEquiv.injective (by
    change shrinkEquiv (shrinkEquiv.symm (unitElementary D (δ g x))) =
      shrinkEquiv (shrinkEquiv.symm (minimalAction IsometricAction.trivial δ g
        (shrinkEquiv (shrinkEquiv.symm (unitElementary D x)))))
    simp only [Equiv.apply_symm_apply]
    change minimalElementary 1 (δ g x) = minimalAction IsometricAction.trivial δ g (minimalElementary 1 x)
    rw [minimalAction_elementary]
    rfl)

omit [TopologicalSpace G] in
theorem unitTensorInverse_equivariant (g : G) (x : Tensor CUnit.{u} D) :
    unitTensorInverse D (tensorAction IsometricAction.trivial δ g x) = δ g (unitTensorInverse D x) :=
  (unitEquiv D).injective (by
    change (unitEquiv D) ((unitEquiv D).symm (tensorAction IsometricAction.trivial δ g x)) =
      unitTensorHom D (δ g ((unitEquiv D).symm x))
    rw [Equiv.apply_symm_apply, unitTensorHom_equivariant]
    exact congrArg (tensorAction IsometricAction.trivial δ g) ((unitEquiv D).apply_symm_apply x).symm)

end Bost.KK.External
