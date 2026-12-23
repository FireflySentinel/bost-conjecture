module

public import Bost.Criterion.Gamma.InducedSquare
public import Bost.Criterion.Gamma.InducedAssembly
public import Bost.Criterion.Haar.GreenNatIso

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.Criterion.Haar.lift Bost.Criterion.Haar.reducedLift
  Bost.Criterion.Haar.point Bost.Analytic.NonUnitalK Bost.Analytic.BanachAlgebraObject.kFunctor
  Bost.LocallyCompact.faithfulCoefficientHilbert Bost.LocallyCompact.faithfulCoefficientRepresentation
  Bost.Criterion.Haar.Green.greenEquiv

attribute [-instance] CompactSpace.sigmaCompact

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest Criterion.Haar Criterion.Haar.Green
  Criterion.Gamma

universe u v

attribute [local instance] Top.group

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)] [hc : CompactSpace H]

local instance assembleStageLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance assembleStageSecondCountable : SecondCountableTopology H :=
  TopologicalSpace.Subtype.secondCountableTopology (H : Set G)

variable {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

local instance assembleStageSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

theorem greenEquiv_assemble (B : Obj.{max u v} ℂ H) (a : Top.space (G := H) S B) :
    greenEquiv.{u,v} μ H ν B ((family ν S).assemble B a) =
      (reducedFamily μ S).assemble (B.ind H) (inducedTop H ν B a) :=
  inducedSquare_assemble.{u,v} H μ ν (fun B => (greenEquiv.{u,v} μ H ν B).toAddMonoidHom)
    (fun {X Y} x z => (greenNatIso_app.{u,v} μ H ν Y _).symm.trans
      ((DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        ((greenNatIso.{u,v} μ H ν).hom.naturality x)) z).trans
        (congrArg ((reducedLift.{max u v, v} μ 0).map ((ClosedInduction.indFunctor.{u,v} H ν).map x))
          (greenNatIso_app.{u,v} μ H ν X z))))
    (fun X Z h => greenEquiv_point.{u,v} H μ ν X Z h) B a

end Bost.Simplicial
