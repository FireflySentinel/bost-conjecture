module

public import Bost.Criterion.Haar.ReducedExactCore
public import Bost.KTheory.HaarCubeComparison

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

open Analytic KTheory HaarCrossedProduct

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  [α.StronglyContinuous] [β.StronglyContinuous] [α.PreservesStar] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (f : A →⋆ₙₐ[ℂ] B) (hf : ∀ g x, f (α g x) = β g (f x))


theorem surjective_universalReducedHaarMap_of_equiv (he : Function.Bijective f) :
    Function.Surjective (universalReducedHaarMap μ f hf) := by
  let q := universalReducedHaarMap μ f hf
  let _ : CompleteSpace ↥(UniversalReducedHaarCrossedProduct α μ) := isClosed_closure.completeSpace_coe
  have hi : Isometry q :=
    AddMonoidHomClass.isometry_of_norm q (norm_universalReducedHaarMap_of_injective μ f hf he.injective)
  have hIso : Isometry f.toNonUnitalAlgHom :=
    AddMonoidHomClass.isometry_of_norm _ (NonUnitalStarAlgHom.norm_map f he.injective)
  have hS := haar_surjective_of_coefficients μ f.toNonUnitalAlgHom hIso hf he.surjective
  have hr : DenseRange q := (denseRange_universalRegularHaarComparison β μ).mono (by
    rintro _ ⟨b,rfl⟩
    obtain ⟨a,ha⟩ := hS b
    exact ⟨universalRegularHaarComparison α μ a,
      (universalReducedHaarMap_apply μ f hf a).trans (congrArg (universalRegularHaarComparison β μ) ha)⟩)
  intro x
  change x ∈ Set.range q
  rw [← hi.isClosedEmbedding.isClosed_range.closure_eq]
  exact hr x

end Bost.LocallyCompact
