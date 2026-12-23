module

public import Bost.KK.External.TensorBase

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
open scoped Pointwise


namespace Bost.KK.External

open OAI.WeakPureInfiniteness

universe u v

variable {A D : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

variable {A' D' : Type u} [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra D']

def precompBoth (π : SpatialRepresentation A' D') (f : A →⋆ₙₐ[ℂ] A')
    (h : D →⋆ₙₐ[ℂ] D') : SpatialRepresentation A D where
  left := π.left
  right := π.right
  leftRep := π.leftRep.comp f
  rightRep := π.rightRep.comp h

def mapBoth (f : A →⋆ₙₐ[ℂ] A') (h : D →⋆ₙₐ[ℂ] D') :
    SpatialAmbient A D →⋆ₙₐ[ℂ] SpatialAmbient A' D' where
  toFun z := ⟨fun π => z (precompBoth π f h), memℓp_infty ⟨‖z‖, by
    rintro _ ⟨π, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem mapBoth_spatialElementary (f : A →⋆ₙₐ[ℂ] A') (h : D →⋆ₙₐ[ℂ] D') (a : A) (d : D) :
    mapBoth f h (spatialElementary a d) = spatialElementary (f a) (h d) := rfl

theorem mapBoth_mem_span (f : A →⋆ₙₐ[ℂ] A') (h : D →⋆ₙₐ[ℂ] D') (z : SpatialAmbient A D)
    (hz : z ∈ Submodule.span ℂ (elementarySet A D)) :
    mapBoth f h z ∈ minimalTensorSubalgebra A' D' := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨a,d⟩,rfl⟩ := hz
    rw [mapBoth_spatialElementary]
    exact spatialElementary_mem _ _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact SMulMemClass.smul_mem r hx

theorem mapBoth_mem (f : A →⋆ₙₐ[ℂ] A') (h : D →⋆ₙₐ[ℂ] D') (z : MinimalTensor A D) :
    mapBoth f h z.val ∈ minimalTensorSubalgebra A' D' := by
  have hz : z.val ∈ closure (Submodule.span ℂ (elementarySet A D) : Set (SpatialAmbient A D)) := by
    rw [← adjoin_elementary_eq_span]
    exact z.property
  let S : Set (SpatialAmbient A D) := (mapBoth f h) ⁻¹' (minimalTensorSubalgebra A' D' : Set _)
  have hc : IsClosed S := isClosed_closure.preimage (nonUnitalStarHom_continuous (mapBoth f h))
  have hs : (Submodule.span ℂ (elementarySet A D) : Set (SpatialAmbient A D)) ⊆ S :=
    fun x hx => mapBoth_mem_span f h x hx
  exact closure_minimal hs hc hz

def minimalMapBoth (f : A →⋆ₙₐ[ℂ] A') (h : D →⋆ₙₐ[ℂ] D') :
    MinimalTensor A D →⋆ₙₐ[ℂ] MinimalTensor A' D' :=
  NonUnitalStarAlgHom.codRestrict
    ((mapBoth f h).comp (NonUnitalStarSubalgebraClass.subtype (minimalTensorSubalgebra A D)))
    (minimalTensorSubalgebra A' D') (mapBoth_mem f h)

@[simp] theorem minimalMapBoth_elementary (f : A →⋆ₙₐ[ℂ] A') (h : D →⋆ₙₐ[ℂ] D') (a : A) (d : D) :
    minimalMapBoth f h (minimalElementary a d) = minimalElementary (f a) (h d) :=
  Subtype.ext (mapBoth_spatialElementary f h a d)

@[simp] theorem minimalMapBoth_component (f : A →⋆ₙₐ[ℂ] A') (h : D →⋆ₙₐ[ℂ] D')
    (z : MinimalTensor A D) (π : SpatialRepresentation A' D') :
    (minimalMapBoth f h z).val π = z.val (precompBoth π f h) := rfl

end Bost.KK.External
