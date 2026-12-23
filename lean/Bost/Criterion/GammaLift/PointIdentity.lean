module

public import Bost.Criterion.GammaLift.PointCycle
public import Bost.Criterion.GammaLift.PointReduced

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap CategoryTheory
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement LocallyCompact Haar TopSide Criterion.Haar
  Criterion.Haar.Top Criterion.Gamma Criterion.Gamma.Regular

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {L : CocompactSubspace G S} (c : Cutoff μ L)

local notation "D" => spaceObj (G := G) ℂ L

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

attribute [local irreducible] reducedTrivialObj reducedClass reducedLift descentKKClass
  descentCycle pointUnit

include c in
theorem descentInverse_point :
    descentInverse.{u,v} μ D L (pointCentral.{u,v} (G := G)) (pointK.{u,v} μ (L := L)) = 𝟙 D :=
  (congrArg (fun z => descentOf z (descentKKClass.{u,v} μ D L (pointCentral.{u,v} (G := G))))
    (reducedClass_pointK.{u,v} μ c)).trans
    ((congrArg (fun K => descentOf (ofHom (pointUnit.{u,v} μ c)) K)
      (descentKKClass_eq.{u,v} μ D L (pointCentral.{u,v} (G := G)))).trans
      (tensorMor_pointUnit_descent.{u,v} μ c))

end Bost.Criterion.GammaLift
