module

public import Bost.Criterion.GammaLift.PointUnitOne
public import Bost.Criterion.GammaLift.PointRange
public import Bost.Criterion.GammaLift.UnitSection
public import Bost.Criterion.GammaLift.StageCentral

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
  Bost.Criterion.Gamma.reducedTrivialObj

def pointCentral : CentralAction (spaceObj (G := G) ℂ L) L :=
  pullbackCentral (G := G) (StageMap.inclusion le_rfl : StageMap L L)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] in
theorem pointCentral_apply (h d : C₀(L, ℂ)) :
    ((pointCentral (G := G) (L := L)).hom h).fst (show (D).alg.carrier from d) =
      (show C₀(L, ℂ) from h * d) :=
  congrArg (· * d) (ZeroAtInftyContinuousMap.ext fun _ => rfl :
    stagePull (G := G) (StageMap.inclusion le_rfl : StageMap L L) h = h)

def pointSection : EquivHom (spaceObj (G := G) ℂ L)
    ((spaceObj (G := G) ℂ L).tensor (reducedTrivialObj μ G (spaceObj (G := G) ℂ L))) :=
  elementSection (spaceObj (G := G) ℂ L) (pointUnit μ c)

theorem pointSection_apply (d : (D).alg.carrier) :
    (pointSection μ c).toHom d =
      External.shrinkUp (OAI.WeakPureInfiniteness.minimalElementary d (pointElement μ c)) := by
  have h := elementSection_apply D (pointUnit μ c) d
  rw [pointUnit_one] at h
  exact h

end Bost.Criterion.GammaLift
