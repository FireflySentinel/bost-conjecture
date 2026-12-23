module

public import Bost.Criterion.Haar.GreenEmbeddingKBase
public import Bost.Criterion.Haar.GreenEmbeddingKInduced
public import Bost.Criterion.Haar.GreenEquivSub
public import Bost.MeyerNest.ClosedInductionHom

@[expose] public noncomputable section

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.Analytic.nonUnitalKComparisonMap
  Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

open CategoryTheory MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

local instance greenECountableSubgroup {G : Type*} [TopologicalSpace G] [Group G]
    [SecondCountableTopology G] (L : Subgroup G) : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance greenELocallyCompactSubgroup {G : Type*} [TopologicalSpace G] [Group G]
    [LocallyCompactSpace G] (L : Subgroup G) [hL : IsClosed (L : Set G)] : LocallyCompactSpace L :=
  hL.locallyCompactSpace

def greenCornerK {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] (L : Subgroup G)
    [IsClosed (L : Set G)] [CompactSpace L] [MeasurableSpace L] [BorelSpace L] (ν : Measure L)
    [IsHaarMeasure ν] [IsProbabilityMeasure ν] [InnerRegular ν] {D : Type (max u v)}
    [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
    [β.StronglyContinuous] [SeparableSpace D] [SeparableSpace (Induced L β)] [BottData ℂ]
    [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] :=
  subCornerK.{max u v} (UniversalReducedHaarCrossedProduct β ν) isClosed_closure
    (UniversalReducedHaarCrossedProduct (inducedAction L β) μ) isClosed_closure
    (baseEmbeddingOf.{u, v} μ L ν β) (inducedEmbeddingOf.{u, v} μ L ν β)
    (kmap_baseEmbeddingOf_bijective.{u, v} μ L ν β)
    (kmap_inducedEmbeddingOf_bijective.{u, v} μ L ν β)

def greenEquiv {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] (L : Subgroup G)
    [IsClosed (L : Set G)] [CompactSpace L] [MeasurableSpace L] [BorelSpace L] (ν : Measure L)
    [IsHaarMeasure ν] [IsProbabilityMeasure ν] [InnerRegular ν] [BottData ℂ]
    [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] (B : Obj.{max u v} ℂ L) :
    (lift.{max u v, v} (𝕜 := ℂ) ν 0).obj B ≃+
      (reducedLift.{max u v, v} μ 0).obj (B.ind.{u,v} L) :=
  letI : SeparableSpace B.alg.carrier := B.admissible.2.2
  letI : SeparableSpace (Induced L B.alg.action) := (B.ind.{u,v} L).admissible.2.2
  letI := subKGroup.{max u v} (UniversalReducedHaarCrossedProduct B.alg.action ν)
    isClosed_closure
  letI := subKGroup.{max u v}
    (UniversalReducedHaarCrossedProduct (B.ind.{u,v} L).alg.action μ) isClosed_closure
  letI := subKGroup.{max u v}
    (UniversalReducedHaarCrossedProduct (inducedAction L B.alg.action) μ) isClosed_closure
  (AddEquiv.ofBijective ((reducedComparisonNat.{max u v, v} ν 0).app B).hom
    (compactComparison_bijective.{max u v, v} ν B 0)).trans
    ((reducedSubEquiv.{max u v, v} ν B).trans
      ((greenCornerK.{u, v} μ L ν B.alg.action).trans
        (reducedSubEquiv.{max u v, v} μ (B.ind.{u,v} L)).symm))

theorem greenEquiv_apply {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] (L : Subgroup G)
    [IsClosed (L : Set G)] [CompactSpace L] [MeasurableSpace L] [BorelSpace L] (ν : Measure L)
    [IsHaarMeasure ν] [IsProbabilityMeasure ν] [InnerRegular ν] [BottData ℂ]
    [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] (B : Obj.{max u v} ℂ L)
    [SeparableSpace B.alg.carrier] [SeparableSpace (Induced L B.alg.action)]
    (x : (lift.{max u v, v} (𝕜 := ℂ) ν 0).obj B) :
    letI := subKGroup.{max u v} (UniversalReducedHaarCrossedProduct B.alg.action ν)
      isClosed_closure
    letI := subKGroup.{max u v}
      (UniversalReducedHaarCrossedProduct (B.ind.{u,v} L).alg.action μ) isClosed_closure
    letI := subKGroup.{max u v}
      (UniversalReducedHaarCrossedProduct (inducedAction L B.alg.action) μ) isClosed_closure
    greenEquiv.{u,v} μ L ν B x =
      (reducedSubEquiv.{max u v, v} μ (B.ind.{u,v} L)).symm
        (greenCornerK.{u, v} μ L ν B.alg.action
          (reducedSubEquiv.{max u v, v} ν B
            ((reducedComparisonNat.{max u v, v} ν 0).app B x))) :=
  rfl

end Bost.Criterion.Haar.Green
