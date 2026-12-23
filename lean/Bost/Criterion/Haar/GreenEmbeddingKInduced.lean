module

public import Bost.Criterion.Haar.GreenCornerSub
public import Bost.Criterion.Haar.GreenEquivEmbedding
public import Bost.Criterion.Haar.GreenEquivCornerApply

@[expose] public noncomputable section

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.Analytic.nonUnitalKComparisonMap
  Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

open MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

theorem bijective_of_addEquiv_apply {A B : Type*} [Add A] [Add B] (e : A ≃+ B) (f : A → B)
    (h : ∀ x, e x = f x) : Bijective f :=
  (funext h : ⇑e = f) ▸ e.bijective

universe u v

local instance embeddingKInducedCountableSubgroup {G : Type v} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (L : Subgroup G) : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

theorem kmap_inducedSubHom_bijective {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [InnerRegular ν] {D : Type (max u v)} [NonUnitalCStarAlgebra D]
    (β : IsometricAction ℂ L D) [β.PreservesStar] [β.StronglyContinuous] [SeparableSpace D]
    [SeparableSpace (Induced L β)] [BottData ℂ] [NeZero (BottData.d ℂ)]
    [NeZero (BottData.c ℂ)] :
    Bijective (nonUnitalKComparisonMap
      (inducedSubHom.{u, v} μ L ν β (faithfulCoefficientRepresentation D)).toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom
        (inducedSubHom.{u, v} μ L ν β (faithfulCoefficientRepresentation D))) (0 : ℤ)) :=
  bijective_of_addEquiv_apply
    (inducedCornerK.{u, v} μ L ν β (faithfulCoefficientRepresentation D)) _
    (inducedCornerK_eq_kmap.{u, v} μ L ν β (faithfulCoefficientRepresentation D))

theorem kmap_inducedEmbeddingOf_bijective {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [InnerRegular ν] {D : Type (max u v)} [NonUnitalCStarAlgebra D]
    (β : IsometricAction ℂ L D) [β.PreservesStar] [β.StronglyContinuous] [SeparableSpace D]
    [SeparableSpace (Induced L β)] [BottData ℂ] [NeZero (BottData.d ℂ)]
    [NeZero (BottData.c ℂ)] :
    SubKBijective (UniversalReducedHaarCrossedProduct (inducedAction L β) μ) isClosed_closure
      (inducedEmbeddingOf.{u, v} μ L ν β) :=
  subKBijective_comp (UniversalReducedHaarCrossedProduct (inducedAction L β) μ) isClosed_closure
    ((inducedModel.{u, v} μ L β).comp (universalSubHom.{max u v, v} μ (inducedAction L β)))
    ((inducedModel_bijective.{u, v} μ L β).comp (universalSubHom_bijective μ (inducedAction L β)))
    (inducedSubHom.{u, v} μ L ν β (faithfulCoefficientRepresentation D))
    (AddEquiv.ofBijective _ (kmap_inducedSubHom_bijective.{u, v} μ L ν β))
    (fun _ => rfl)

end Bost.Criterion.Haar.Green
