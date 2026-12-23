module

public import Bost.Criterion.Haar.GreenEquivEmbedding
public import Bost.LocallyCompact.HaarReducedFunctoriality

@[expose] public noncomputable section

attribute [-instance] Complex.instNormedField Complex.instDenselyNormedField

open MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace
open scoped CStarAlgebra

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

theorem starHom_square_of_denseRange {X A A' E E' : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra E']
    (ψ : E →⋆ₙₐ[ℂ] E') (i : A →⋆ₙₐ[ℂ] E) (i' : A' →⋆ₙₐ[ℂ] E') (r : A →⋆ₙₐ[ℂ] A')
    (j : X → A) (hj : DenseRange j) (h : ∀ g, ψ (i (j g)) = i' (r (j g))) (x : A) :
    ψ (i x) = i' (r x) :=
  congrFun (hj.equalizer
    ((continuous_nonUnitalCStarHom ψ).comp (continuous_nonUnitalCStarHom i))
    ((continuous_nonUnitalCStarHom i').comp (continuous_nonUnitalCStarHom r)) (funext h)) x

universe u v

local instance inducedNaturalCountableSubgroup {G : Type v} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (L : Subgroup G) : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance inducedNaturalOrder {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (L : Subgroup G) [CompactSpace L] {D : Type (max u v)}
    [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
    [β.StronglyContinuous] : PartialOrder (Induced L β) :=
  CStarAlgebra.spectralOrder _

local instance inducedNaturalStarOrder {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (L : Subgroup G) [CompactSpace L] {D : Type (max u v)}
    [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
    [β.StronglyContinuous] : StarOrderedRing (Induced L β) :=
  CStarAlgebra.spectralOrderedRing _

local instance inducedNaturalCoefficientOrder.{w} {D : Type w} [NonUnitalCStarAlgebra D] :
    PartialOrder D :=
  CStarAlgebra.spectralOrder _

local instance inducedNaturalCoefficientStarOrder.{w} {D : Type w}
    [NonUnitalCStarAlgebra D] : StarOrderedRing D :=
  CStarAlgebra.spectralOrderedRing _

theorem inducedEmbeddingOf_square {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [InnerRegular ν] {D D' : Type (max u v)} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra D']
    (β : IsometricAction ℂ L D) [β.PreservesStar] [β.StronglyContinuous]
    (β' : IsometricAction ℂ L D') [β'.PreservesStar] [β'.StronglyContinuous]
    (ψ : LinkingSub.{u, v} μ L ν β (faithfulCoefficientRepresentation D) →⋆ₙₐ[ℂ]
      LinkingSub.{u, v} μ L ν β' (faithfulCoefficientRepresentation D'))
    (Φ : Induced L β →⋆ₙₐ[ℂ] Induced L β')
    (hΦ : ∀ k a, Φ (inducedAction L β k a) = inducedAction L β' k (Φ a))
    (hind : ∀ (g : HaarCrossedProduct (inducedAction L β) μ)
      (h : inducedBlock μ L ν (inducedIntegrated μ L β (faithfulCoefficientRepresentation D) g) ∈
        linkingAlgebra μ L ν β (faithfulCoefficientRepresentation D)),
      (ψ (ClosedSub.mk _ h)).val = inducedBlock μ L ν
        (inducedIntegrated μ L β' (faithfulCoefficientRepresentation D')
          (HaarCrossedProduct.mapCoefficients Φ.toNonUnitalAlgHom
            (continuous_nonUnitalCStarHom Φ) hΦ g)))
    (x : UniversalReducedHaarCrossedProduct (inducedAction L β) μ) :
    ψ (inducedEmbeddingOf.{u, v} μ L ν β x) =
      inducedEmbeddingOf.{u, v} μ L ν β' (universalReducedHaarMap μ Φ hΦ x) := by
  let : NonUnitalCStarAlgebra (UniversalReducedHaarCrossedProduct (inducedAction L β) μ) :=
    universalReducedHaarCStarAlgebra (inducedAction L β) μ
  let : NonUnitalCStarAlgebra (UniversalReducedHaarCrossedProduct (inducedAction L β') μ) :=
    universalReducedHaarCStarAlgebra (inducedAction L β') μ
  refine starHom_square_of_denseRange ψ (inducedEmbeddingOf.{u, v} μ L ν β)
    (inducedEmbeddingOf.{u, v} μ L ν β') (universalReducedHaarMap μ Φ hΦ)
    (universalRegularHaarComparison (inducedAction L β) μ)
    (denseRange_universalRegularHaarComparison (inducedAction L β) μ) (fun g => ?_) x
  have h₁ : inducedEmbeddingOf.{u, v} μ L ν β
        (universalRegularHaarComparison (inducedAction L β) μ g) =
      ClosedSub.mk (inducedBlock μ L ν
          (inducedIntegrated μ L β (faithfulCoefficientRepresentation D) g))
        (induced_block_mem μ L ν β (faithfulCoefficientRepresentation D) _
          (inducedIntegrated_mem μ L β (faithfulCoefficientRepresentation D) g)) :=
    ClosedSub.ext (inducedEmbeddingOf_val.{u, v} μ L ν β g)
  refine (congrArg ψ h₁).trans (ClosedSub.ext ((hind g _).trans ?_))
  refine (inducedEmbeddingOf_val.{u, v} μ L ν β'
    (HaarCrossedProduct.mapCoefficients Φ.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom Φ) hΦ g)).symm.trans ?_
  exact congrArg (fun t => (inducedEmbeddingOf.{u, v} μ L ν β' t).val)
    (universalReducedHaarMap_apply μ Φ hΦ g).symm

theorem inducedSquare_elementwise {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [InnerRegular ν] {D D' : Type (max u v)} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra D']
    (β : IsometricAction ℂ L D) [β.PreservesStar] [β.StronglyContinuous]
    (β' : IsometricAction ℂ L D') [β'.PreservesStar] [β'.StronglyContinuous]
    (ψ : LinkingSub.{u, v} μ L ν β (faithfulCoefficientRepresentation D) →⋆ₙₐ[ℂ]
      LinkingSub.{u, v} μ L ν β' (faithfulCoefficientRepresentation D'))
    (Φ : Induced L β →⋆ₙₐ[ℂ] Induced L β')
    (hΦ : ∀ k a, Φ (inducedAction L β k a) = inducedAction L β' k (Φ a))
    (hind : ∀ (g : HaarCrossedProduct (inducedAction L β) μ)
      (h : inducedBlock μ L ν (inducedIntegrated μ L β (faithfulCoefficientRepresentation D) g) ∈
        linkingAlgebra μ L ν β (faithfulCoefficientRepresentation D)),
      (ψ (ClosedSub.mk _ h)).val = inducedBlock μ L ν
        (inducedIntegrated μ L β' (faithfulCoefficientRepresentation D')
          (HaarCrossedProduct.mapCoefficients Φ.toNonUnitalAlgHom
            (continuous_nonUnitalCStarHom Φ) hΦ g)))
    (y : UniversalReducedHaarCrossedProduct (inducedAction L β) μ) :
    ψ (inducedSubHom.{u, v} μ L ν β (faithfulCoefficientRepresentation D)
        (inducedModel.{u, v} μ L β (universalSubHom.{max u v, v} μ (inducedAction L β) y))) =
      inducedSubHom.{u, v} μ L ν β' (faithfulCoefficientRepresentation D')
        (inducedModel.{u, v} μ L β' (universalSubHom.{max u v, v} μ (inducedAction L β')
          (universalReducedHaarMap μ Φ hΦ y))) :=
  inducedEmbeddingOf_square.{u, v} μ L ν β β' ψ Φ hΦ hind y

end Bost.Criterion.Haar.Green
