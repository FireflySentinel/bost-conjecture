module

public import Bost.LocallyCompact.HaarReducedRegularComparison

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

open scoped Bost.LocallyCompact

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K))


theorem haarReducedRegularComparison_apply (hρ : Function.Injective ρ) (a : HaarCrossedProduct α μ) :
    haarReducedRegularComparison α μ ρ σ hρ (regularComparisonLinear α μ ρ a) = regularComparisonLinear α μ σ a := by
  exact haarReducedRegularComparison_onDense α μ ρ σ hρ a

theorem haarReducedRegularEquiv_apply (hρ : Function.Injective ρ) (hσ : Function.Injective σ)
    (a : HaarCrossedProduct α μ) :
    (haarReducedRegularEquiv α μ ρ σ hρ hσ).toLinearIsometryEquiv (regularComparisonLinear α μ ρ a) =
      regularComparisonLinear α μ σ a := by
  change haarReducedRegularComparison α μ ρ σ hρ (regularComparisonLinear α μ ρ a) =
    regularComparisonLinear α μ σ a
  exact haarReducedRegularComparison_apply α μ ρ σ hρ a

end Bost.LocallyCompact
