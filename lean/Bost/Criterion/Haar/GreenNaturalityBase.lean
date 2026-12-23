module

public import Bost.Criterion.Haar.GreenNaturalityInduced

@[expose] public noncomputable section

attribute [-instance] Complex.instNormedField Complex.instDenselyNormedField

open MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace
open scoped CStarAlgebra

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

local instance baseNaturalCountableSubgroup {G : Type v} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (L : Subgroup G) : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance baseNaturalCoefficientOrder.{w} {D : Type w} [NonUnitalCStarAlgebra D] :
    PartialOrder D :=
  CStarAlgebra.spectralOrder _

local instance baseNaturalCoefficientStarOrder.{w} {D : Type w}
    [NonUnitalCStarAlgebra D] : StarOrderedRing D :=
  CStarAlgebra.spectralOrderedRing _

theorem baseEmbeddingOf_square {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [InnerRegular ν] {D D' : Type (max u v)} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra D']
    (β : IsometricAction ℂ L D) [β.PreservesStar] [β.StronglyContinuous]
    (β' : IsometricAction ℂ L D') [β'.PreservesStar] [β'.StronglyContinuous]
    (ψ : LinkingSub.{u, v} μ L ν β (faithfulCoefficientRepresentation D) →⋆ₙₐ[ℂ]
      LinkingSub.{u, v} μ L ν β' (faithfulCoefficientRepresentation D'))
    (φ : D →⋆ₙₐ[ℂ] D') (hφ : ∀ k a, φ (β k a) = β' k (φ a))
    (hbase : ∀ (g : HaarCrossedProduct β ν)
      (h : baseBlock μ L ν (baseIntegrated L ν β (faithfulCoefficientRepresentation D) g) ∈
        linkingAlgebra μ L ν β (faithfulCoefficientRepresentation D)),
      (ψ (ClosedSub.mk _ h)).val = baseBlock μ L ν
        (baseIntegrated L ν β' (faithfulCoefficientRepresentation D')
          (HaarCrossedProduct.mapCoefficients φ.toNonUnitalAlgHom
            (continuous_nonUnitalCStarHom φ) hφ g)))
    (x : UniversalReducedHaarCrossedProduct β ν) :
    ψ (baseEmbeddingOf.{u, v} μ L ν β x) =
      baseEmbeddingOf.{u, v} μ L ν β' (universalReducedHaarMap ν φ hφ x) := by
  let : NonUnitalCStarAlgebra (UniversalReducedHaarCrossedProduct β ν) :=
    universalReducedHaarCStarAlgebra β ν
  let : NonUnitalCStarAlgebra (UniversalReducedHaarCrossedProduct β' ν) :=
    universalReducedHaarCStarAlgebra β' ν
  refine starHom_square_of_denseRange ψ (baseEmbeddingOf.{u, v} μ L ν β)
    (baseEmbeddingOf.{u, v} μ L ν β') (universalReducedHaarMap ν φ hφ)
    (universalRegularHaarComparison β ν)
    (denseRange_universalRegularHaarComparison β ν) (fun g => ?_) x
  have h₁ : baseEmbeddingOf.{u, v} μ L ν β (universalRegularHaarComparison β ν g) =
      ClosedSub.mk (baseBlock μ L ν
          (baseIntegrated L ν β (faithfulCoefficientRepresentation D) g))
        (base_block_mem μ L ν β (faithfulCoefficientRepresentation D) _
          (baseIntegrated_mem L ν β (faithfulCoefficientRepresentation D) g)) :=
    ClosedSub.ext rfl
  refine (congrArg ψ h₁).trans (ClosedSub.ext ((hbase g _).trans ?_))
  exact congrArg (fun t => (baseEmbeddingOf.{u, v} μ L ν β' t).val)
    (universalReducedHaarMap_apply ν φ hφ g).symm

theorem baseSquare_elementwise {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [InnerRegular ν] {D D' : Type (max u v)} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra D']
    (β : IsometricAction ℂ L D) [β.PreservesStar] [β.StronglyContinuous]
    (β' : IsometricAction ℂ L D') [β'.PreservesStar] [β'.StronglyContinuous]
    (ψ : LinkingSub.{u, v} μ L ν β (faithfulCoefficientRepresentation D) →⋆ₙₐ[ℂ]
      LinkingSub.{u, v} μ L ν β' (faithfulCoefficientRepresentation D'))
    (φ : D →⋆ₙₐ[ℂ] D') (hφ : ∀ k a, φ (β k a) = β' k (φ a))
    (hbase : ∀ (g : HaarCrossedProduct β ν)
      (h : baseBlock μ L ν (baseIntegrated L ν β (faithfulCoefficientRepresentation D) g) ∈
        linkingAlgebra μ L ν β (faithfulCoefficientRepresentation D)),
      (ψ (ClosedSub.mk _ h)).val = baseBlock μ L ν
        (baseIntegrated L ν β' (faithfulCoefficientRepresentation D')
          (HaarCrossedProduct.mapCoefficients φ.toNonUnitalAlgHom
            (continuous_nonUnitalCStarHom φ) hφ g)))
    (x : UniversalReducedHaarCrossedProduct β ν) :
    ψ (baseSubHom.{u, v} μ L ν β (faithfulCoefficientRepresentation D)
        (baseModel.{u, v} L ν β x)) =
      baseSubHom.{u, v} μ L ν β' (faithfulCoefficientRepresentation D')
        (baseModel.{u, v} L ν β' (universalReducedHaarMap ν φ hφ x)) :=
  baseEmbeddingOf_square.{u, v} μ L ν β β' ψ φ hφ hbase x

end Bost.Criterion.Haar.Green
