module

public import Bost.Criterion.Haar.GreenEquiv
public import Bost.Criterion.Haar.GreenCornerSubLaws
public import Bost.Criterion.Haar.GreenNaturality
public import Bost.Criterion.Haar.GreenEquivSubMap

@[expose] public noncomputable section

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.Analytic.nonUnitalKComparisonMap
  Bost.Criterion.Haar.Green.SubK Bost.Criterion.Haar.Green.subKGroup
  Bost.Criterion.Haar.Green.subKMap Bost.Criterion.Haar.Green.subKClass
  Bost.Criterion.Haar.Green.subKPush Bost.Criterion.Haar.Green.subCornerK
  Bost.Criterion.Haar.Green.reducedSubEquiv Bost.Criterion.Haar.lift
  Bost.Criterion.Haar.reducedLift Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

open CategoryTheory MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace
open scoped CStarAlgebra

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

local instance greenNatCountableSubgroup {G : Type*} [TopologicalSpace G] [Group G]
    [SecondCountableTopology G] (L : Subgroup G) : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance greenNatLocallyCompactSubgroup {G : Type*} [TopologicalSpace G] [Group G]
    [LocallyCompactSpace G] (L : Subgroup G) [hL : IsClosed (L : Set G)] : LocallyCompactSpace L :=
  hL.locallyCompactSpace

local instance greenNatCoefficientOrder.{w} {D : Type w} [NonUnitalCStarAlgebra D] :
    PartialOrder D :=
  CStarAlgebra.spectralOrder _

local instance greenNatCoefficientStarOrder.{w} {D : Type w} [NonUnitalCStarAlgebra D] :
    StarOrderedRing D :=
  CStarAlgebra.spectralOrderedRing _

local instance greenNatInducedOrder {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (L : Subgroup G) [CompactSpace L] {D : Type (max u v)}
    [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
    [β.StronglyContinuous] : PartialOrder (Induced L β) :=
  CStarAlgebra.spectralOrder _

local instance greenNatInducedStarOrder {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (L : Subgroup G) [CompactSpace L] {D : Type (max u v)}
    [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
    [β.StronglyContinuous] : StarOrderedRing (Induced L β) :=
  CStarAlgebra.spectralOrderedRing _

theorem greenCornerK_natural {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] (L : Subgroup G)
    [IsClosed (L : Set G)] [CompactSpace L] [MeasurableSpace L] [BorelSpace L] (ν : Measure L)
    [IsHaarMeasure ν] [IsProbabilityMeasure ν] [InnerRegular ν] [BottData ℂ]
    [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] {B B' : Obj.{max u v} ℂ L} (f : EquivHom B B')
    [SeparableSpace B.alg.carrier] [SeparableSpace B'.alg.carrier]
    [SeparableSpace (Induced L B.alg.action)] [SeparableSpace (Induced L B'.alg.action)]
    (x : SubK.{max u v} (UniversalReducedHaarCrossedProduct B.alg.action ν) isClosed_closure) :
    greenCornerK.{u, v} μ L ν B'.alg.action
        (subKPush.{max u v} (UniversalReducedHaarCrossedProduct B.alg.action ν) isClosed_closure
          (UniversalReducedHaarCrossedProduct B'.alg.action ν) isClosed_closure
          (universalReducedHaarMap ν f.toHom f.equivariant) x) =
      subKPush.{max u v}
        (UniversalReducedHaarCrossedProduct (inducedAction L B.alg.action) μ) isClosed_closure
        (UniversalReducedHaarCrossedProduct (inducedAction L B'.alg.action) μ) isClosed_closure
        (universalReducedHaarMap μ (ClosedInduction.indHom.{u,v} L f).toHom
          (ClosedInduction.indHom.{u,v} L f).equivariant)
        (greenCornerK.{u, v} μ L ν B.alg.action x) :=
  (exists_linkingSubTransfer.{u,v} μ L ν f).elim fun ψ h =>
    subCornerK_natural.{max u v}
      (UniversalReducedHaarCrossedProduct B.alg.action ν) isClosed_closure
      (UniversalReducedHaarCrossedProduct (inducedAction L B.alg.action) μ) isClosed_closure
      (UniversalReducedHaarCrossedProduct B'.alg.action ν) isClosed_closure
      (UniversalReducedHaarCrossedProduct (inducedAction L B'.alg.action) μ) isClosed_closure
      (baseEmbeddingOf.{u, v} μ L ν B.alg.action) (inducedEmbeddingOf.{u, v} μ L ν B.alg.action)
      (baseEmbeddingOf.{u, v} μ L ν B'.alg.action) (inducedEmbeddingOf.{u, v} μ L ν B'.alg.action)
      (kmap_baseEmbeddingOf_bijective.{u, v} μ L ν B.alg.action)
      (kmap_inducedEmbeddingOf_bijective.{u, v} μ L ν B.alg.action)
      (kmap_baseEmbeddingOf_bijective.{u, v} μ L ν B'.alg.action)
      (kmap_inducedEmbeddingOf_bijective.{u, v} μ L ν B'.alg.action)
      (universalReducedHaarMap ν f.toHom f.equivariant)
      (universalReducedHaarMap μ (ClosedInduction.indHom.{u,v} L f).toHom
        (ClosedInduction.indHom.{u,v} L f).equivariant)
      ψ h.1 h.2 x

theorem greenComparison_natural {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L] [MeasurableSpace L]
    [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν] [InnerRegular ν]
    [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] {B B' : Obj.{max u v} ℂ L}
    (f : EquivHom B B') (x : (lift.{max u v, v} (𝕜 := ℂ) ν 0).obj B) :
    (reducedComparisonNat.{max u v, v} ν 0).app B'
        ((lift.{max u v, v} (𝕜 := ℂ) ν 0).map (ofHom f) x) =
      (reducedLift.{max u v, v} ν 0).map (ofHom f)
        ((reducedComparisonNat.{max u v, v} ν 0).app B x) :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    ((reducedComparisonNat.{max u v, v} ν 0).naturality (ofHom f))) x

theorem reducedSubEquiv_map_induced {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] (L : Subgroup G)
    [IsClosed (L : Set G)] [CompactSpace L] [BottData ℂ]
    [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] {B B' : Obj.{max u v} ℂ L} (f : EquivHom B B')
    (z : (reducedLift.{max u v, v} μ 0).obj (B.ind.{u,v} L)) :
    reducedSubEquiv.{max u v, v} μ (B'.ind.{u,v} L)
          ((reducedLift.{max u v, v} μ 0).map (ofHom (ClosedInduction.indHom.{u,v} L f)) z) =
        subKPush.{max u v}
          (UniversalReducedHaarCrossedProduct (inducedAction L B.alg.action) μ) isClosed_closure
          (UniversalReducedHaarCrossedProduct (inducedAction L B'.alg.action) μ) isClosed_closure
          (universalReducedHaarMap μ (ClosedInduction.indHom.{u,v} L f).toHom
            (ClosedInduction.indHom.{u,v} L f).equivariant)
          (reducedSubEquiv.{max u v, v} μ (B.ind.{u,v} L) z) :=
  reducedSubEquiv_map.{max u v, v} μ (ClosedInduction.indHom.{u,v} L f) z

theorem reducedSubEquiv_greenEquiv {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν] [InnerRegular ν] [BottData ℂ]
    [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] (B : Obj.{max u v} ℂ L)
    [SeparableSpace B.alg.carrier] [SeparableSpace (Induced L B.alg.action)]
    (x : (lift.{max u v, v} (𝕜 := ℂ) ν 0).obj B) :
    reducedSubEquiv.{max u v, v} μ (B.ind.{u,v} L) (greenEquiv.{u,v} μ L ν B x) =
      greenCornerK.{u, v} μ L ν B.alg.action
        (reducedSubEquiv.{max u v, v} ν B ((reducedComparisonNat.{max u v, v} ν 0).app B x)) :=
  letI := subKGroup.{max u v}
    (UniversalReducedHaarCrossedProduct (B.ind.{u,v} L).alg.action μ) isClosed_closure
  (congrArg (reducedSubEquiv.{max u v, v} μ (B.ind.{u,v} L))
    (greenEquiv_apply.{u,v} μ L ν B x)).trans (AddEquiv.apply_symm_apply _ _)

theorem greenEquiv_natural {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] (L : Subgroup G)
    [IsClosed (L : Set G)] [CompactSpace L] [MeasurableSpace L] [BorelSpace L] (ν : Measure L)
    [IsHaarMeasure ν] [IsProbabilityMeasure ν] [InnerRegular ν] [BottData ℂ]
    [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] {B B' : Obj.{max u v} ℂ L} (f : EquivHom B B')
    (x : (lift.{max u v, v} (𝕜 := ℂ) ν 0).obj B) :
    greenEquiv.{u,v} μ L ν B' ((lift.{max u v, v} (𝕜 := ℂ) ν 0).map (ofHom f) x) =
      (reducedLift.{max u v, v} μ 0).map (ofHom (ClosedInduction.indHom.{u,v} L f))
        (greenEquiv.{u,v} μ L ν B x) := by
  let : SeparableSpace B.alg.carrier := B.admissible.2.2
  let : SeparableSpace B'.alg.carrier := B'.admissible.2.2
  let : SeparableSpace (Induced L B.alg.action) := (B.ind.{u,v} L).admissible.2.2
  let : SeparableSpace (Induced L B'.alg.action) := (B'.ind.{u,v} L).admissible.2.2
  let := subKGroup.{max u v}
    (UniversalReducedHaarCrossedProduct (B'.ind.{u,v} L).alg.action μ) isClosed_closure
  exact (reducedSubEquiv.{max u v, v} μ (B'.ind.{u,v} L)).injective
    ((reducedSubEquiv_greenEquiv.{u,v} μ L ν B' _).trans
      ((congrArg (fun z => greenCornerK.{u, v} μ L ν B'.alg.action
          (reducedSubEquiv.{max u v, v} ν B' z)) (greenComparison_natural.{u,v} L ν f x)).trans
        ((congrArg (greenCornerK.{u, v} μ L ν B'.alg.action)
            (reducedSubEquiv_map.{max u v, v} ν f _)).trans
          ((greenCornerK_natural.{u,v} μ L ν f _).trans
            ((congrArg (subKPush.{max u v}
                  (UniversalReducedHaarCrossedProduct (inducedAction L B.alg.action) μ)
                  isClosed_closure
                  (UniversalReducedHaarCrossedProduct (inducedAction L B'.alg.action) μ)
                  isClosed_closure
                  (universalReducedHaarMap μ (ClosedInduction.indHom.{u,v} L f).toHom
                    (ClosedInduction.indHom.{u,v} L f).equivariant))
                (reducedSubEquiv_greenEquiv.{u,v} μ L ν B x).symm).trans
              (reducedSubEquiv_map_induced.{u,v} μ L f _).symm)))))

end Bost.Criterion.Haar.Green
