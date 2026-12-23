module

public import Bost.LocallyCompact.HaarReducedFunctoriality
public import Bost.LocallyCompact.HaarReducedRegularComparisonFormula

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic LocallyCompact

variable {G A A' K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra A']
  [PartialOrder A'] [StarOrderedRing A'] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G A'}
  [α.StronglyContinuous] [β.StronglyContinuous] [α.PreservesStar] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem comparison_coefficientMap (σ : A' →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (φ : A →⋆ₙₐ[ℂ] A')
    (hφ : ∀ g a, φ (α g a) = β g (φ a)) (b : HaarCrossedProduct α μ) :
    (haarReducedRegularComparison β μ (faithfulCoefficientRepresentation A') σ
      (faithfulCoefficientRepresentation_injective A')
      (universalReducedHaarMap μ φ hφ (universalRegularHaarComparison α μ b))).val =
      (haarRegularCovariant β μ σ.toNonUnitalAlgHom
        (NonUnitalStarAlgHom.norm_apply_le σ)).integratedHaar μ (show Lp A' 1 μ from
          HaarCrossedProduct.mapCoefficients (μ := μ) (α := α) (β := β) φ.toNonUnitalAlgHom
            (continuous_nonUnitalCStarHom φ) hφ b) := by
  rw [universalReducedHaarMap_apply]
  exact congrArg Subtype.val (haarReducedRegularComparison_apply β μ
    (faithfulCoefficientRepresentation A') σ (faithfulCoefficientRepresentation_injective A') _)

end Bost.Criterion.Gamma
