module

public import Bost.LocallyCompact.HaarReducedRegularComparison

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Gamma

open Analytic LocallyCompact

theorem haarReducedRegularComparison_injective {G A H K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedSpace ℝ K]
    [IsScalarTower ℝ ℂ K] [CompleteSpace K]
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (hρ : Function.Injective ρ)
    (hσ : Function.Injective σ) :
    Function.Injective (haarReducedRegularComparison α μ ρ σ hρ) := by
  let F := haarReducedRegularComparison α μ ρ σ hρ
  let I := haarReducedRegularComparison α μ σ ρ hσ
  have h : ∀ x, I (F x) = x := by
    intro x
    refine isClosed_property (denseRegularComparison α μ ρ)
      (isClosed_eq ((continuous_haarReducedRegularComparison α μ σ ρ hσ).comp
        (continuous_haarReducedRegularComparison α μ ρ σ hρ)) continuous_id)
      (fun a => ?_) x
    exact (congrArg I (haarReducedRegularComparison_onDense α μ ρ σ hρ a)).trans
      (haarReducedRegularComparison_onDense α μ σ ρ hσ a)
  exact Function.LeftInverse.injective h

end Bost.Criterion.Gamma
