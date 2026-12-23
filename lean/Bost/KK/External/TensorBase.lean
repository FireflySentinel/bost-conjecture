module

public import OAI.Analysis.WeakInfiniteness.TensorFunctoriality
public import Mathlib.Topology.MetricSpace.PiNat

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
open scoped Pointwise


namespace Bost.KK.External

open OAI.WeakPureInfiniteness

universe u v

variable {A D : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

abbrev elementarySet (A D : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D] :=
  Set.range fun p : A × D => spatialElementary p.1 p.2

theorem adjoin_elementary_eq_span :
    (NonUnitalStarAlgebra.adjoin ℂ (elementarySet A D)).toSubmodule =
      Submodule.span ℂ (elementarySet A D) := by
  let S : Subsemigroup (SpatialAmbient A D) :=
    { carrier := elementarySet A D
      mul_mem' := by
        rintro _ _ ⟨⟨a, d⟩, rfl⟩ ⟨⟨b, e⟩, rfl⟩
        exact ⟨(a * b, d * e), spatialElementary_mul a b d e⟩ }
  have hstar : star (elementarySet A D) ⊆ elementarySet A D := by
    intro z hz
    obtain ⟨⟨a, d⟩, he⟩ := Set.mem_star.mp hz
    refine ⟨(star a, star d), ?_⟩
    change spatialElementary a d = star z at he
    change spatialElementary (star a) (star d) = z
    rw [spatialElementary_star, he, star_star]
  rw [NonUnitalStarAlgebra.adjoin_eq_span, Set.union_eq_left.mpr hstar]
  change Submodule.span ℂ ((Subsemigroup.closure (S : Set (SpatialAmbient A D))) : Set (SpatialAmbient A D)) = _
  rw [Subsemigroup.closure_eq]
  rfl

def spatialBilinear (A D : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D] :
    A →L[ℂ] D →L[ℂ] SpatialAmbient A D :=
  (LinearMap.mk₂ ℂ spatialElementary spatialElementary_add_left spatialElementary_smul_left
    spatialElementary_add_right spatialElementary_smul_right).mkContinuous₂ 1
    (fun a d => by rw [one_mul]; exact norm_spatialElementary_le a d)

@[simp] theorem spatialBilinear_apply (a : A) (d : D) :
    spatialBilinear A D a d = spatialElementary a d := rfl

instance minimalSeparable [SeparableSpace A] [SeparableSpace D] : SeparableSpace (MinimalTensor A D) := by
  have h : IsSeparable (elementarySet A D) := isSeparable_range (spatialBilinear A D).continuous₂
  have hs := (h.span (R := ℂ)).closure
  rw [← adjoin_elementary_eq_span] at hs
  exact hs.separableSpace

theorem smallOfSeparable (X : Type*) [MetricSpace X] [SeparableSpace X] : Small.{u} X := by
  obtain ⟨f, hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  exact small_of_injective hf.injective

instance minimalSmall [SeparableSpace A] [SeparableSpace D] : Small.{u} (MinimalTensor A D) :=
  smallOfSeparable _

end Bost.KK.External
