module

public import Bost.Criterion.Haar.GreenEquivEmbedding
public import Bost.Criterion.Haar.GreenCornerEquiv
public import Bost.Criterion.Haar.GreenCornerSub
public import Bost.Criterion.Haar.GreenEmbeddingKInduced

@[expose] public noncomputable section

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.Analytic.nonUnitalKComparisonMap
  Bost.LocallyCompact.faithfulCoefficientHilbert Bost.LocallyCompact.faithfulCoefficientRepresentation

open MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

local instance embeddingKBaseCountableSubgroup {G : Type v} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (L : Subgroup G) : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

theorem kmap_baseSubHom_bijective {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [InnerRegular ν] {D : Type (max u v)} [NonUnitalCStarAlgebra D]
    (β : IsometricAction ℂ L D) [β.PreservesStar] [β.StronglyContinuous] [SeparableSpace D]
    [SeparableSpace (Induced L β)] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] :
    Bijective (nonUnitalKComparisonMap
      (baseSubHom.{u, v} μ L ν β (faithfulCoefficientRepresentation D)).toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom
        (baseSubHom.{u, v} μ L ν β (faithfulCoefficientRepresentation D))) (0 : ℤ)) :=
  bijective_of_addEquiv_apply
    (baseCornerK.{u, v} μ L ν β (faithfulCoefficientRepresentation D)) _
    (baseCornerK_eq_kmap.{u, v} μ L ν β (faithfulCoefficientRepresentation D))

theorem kmap_baseEmbeddingOf_bijective {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [InnerRegular ν] {D : Type (max u v)} [NonUnitalCStarAlgebra D]
    (β : IsometricAction ℂ L D) [β.PreservesStar] [β.StronglyContinuous] [SeparableSpace D]
    [SeparableSpace (Induced L β)] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] :
    SubKBijective (UniversalReducedHaarCrossedProduct β ν) isClosed_closure
      (baseEmbeddingOf.{u, v} μ L ν β) :=
  subKBijective_comp (UniversalReducedHaarCrossedProduct β ν) isClosed_closure
    (baseModel.{u, v} L ν β) (baseModel_bijective.{u, v} L ν β)
    (baseSubHom.{u, v} μ L ν β (faithfulCoefficientRepresentation D))
    (AddEquiv.ofBijective _ (kmap_baseSubHom_bijective.{u, v} μ L ν β))
    (fun _ => rfl)

end Bost.Criterion.Haar.Green
