module

public import Bost.Criterion.GammaLift.PointUnit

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
  Bost.LocallyCompact.faithfulCoefficientRepresentation

theorem pointUnit_one :
    (pointUnit μ c).toHom
      (ULift.up (1 : ℂ) : (Obj.unit : Obj.{max u v} ℂ G).alg.carrier) = pointElement μ c :=
  projectionUnit_one _ _ _ _ _

end Bost.Criterion.GammaLift
