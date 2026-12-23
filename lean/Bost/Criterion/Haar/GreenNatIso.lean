module

public import Bost.Criterion.Haar.GreenEquiv
public import Bost.Criterion.Haar.GreenEquivNatural
public import Bost.MeyerNest.ClosedInductionHom
public import Bost.MeyerNest.ClosedInductionFunctor
public import Bost.Criterion.Naturality

@[expose] public noncomputable section

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation
attribute [-instance] CompactSpace.sigmaCompact

open CategoryTheory MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function
  TopologicalSpace
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace CStarAlgebra
  Topology ZeroAtInfty

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [hL : IsClosed (L : Set G)] [CompactSpace L]

local instance greenICountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance greenILocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

variable [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]


def greenComponent (B : Obj.{max u v} ℂ L) :
    (lift.{max u v, v} (𝕜 := ℂ) ν 0).obj B ≅
      (ClosedInduction.indFunctor.{u,v} L ν ⋙ reducedLift.{max u v, v} μ 0).obj B :=
  (greenEquiv.{u,v} μ L ν B).toAddCommGrpIso

def greenNatIso : lift.{max u v, v} (𝕜 := ℂ) ν 0 ≅
    ClosedInduction.indFunctor.{u,v} L ν ⋙ reducedLift.{max u v, v} μ 0 :=
  NatIso.ofComponents (greenComponent.{u,v} μ L ν) fun x =>
    Criterion.naturality (U := lift.{max u v, v} (𝕜 := ℂ) ν 0)
      (V := ClosedInduction.indFunctor.{u,v} L ν ⋙ reducedLift.{max u v, v} μ 0)
      (fun A => (greenComponent.{u,v} μ L ν A).hom) (fun {A B} f => by
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        change greenEquiv.{u,v} μ L ν B ((lift.{max u v, v} (𝕜 := ℂ) ν 0).map (ofHom f) z) =
          (reducedLift.{max u v, v} μ 0).map ((ClosedInduction.indFunctor.{u,v} L ν).map (ofHom f))
            (greenEquiv.{u,v} μ L ν A z)
        exact (greenEquiv_natural.{u,v} μ L ν f z).trans
          (congrArg (fun m => (reducedLift.{max u v, v} μ 0).map m (greenEquiv.{u,v} μ L ν A z))
            (ClosedInduction.indFunctor_ofHom.{u,v} L ν f).symm)) x

theorem greenNatIso_app (B : Obj.{max u v} ℂ L) (x : (lift.{max u v, v} (𝕜 := ℂ) ν 0).obj B) :
    (greenNatIso.{u,v} μ L ν).hom.app B x = greenEquiv.{u,v} μ L ν B x := rfl


end Bost.Criterion.Haar.Green
