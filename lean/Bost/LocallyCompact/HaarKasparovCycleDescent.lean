module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.KasparovAveragingCompact
public import Bost.LocallyCompact.HaarKasparovOrdinaryCycle

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace

namespace Bost.Analytic.ContinuousKasparovCycle

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] [SeparableSpace B]

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ



def descendNormContinuousCycle (hOrbit : Continuous fun g : G => c.E.translate g c.operator) :=
  let r := NormedSpace.restrictScalars ℝ ℂ c.E.hilbert.V
  letI : NormedSpace ℝ c.E.hilbert.V := r
  let ht : IsScalarTower ℝ ℂ c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  @haarOrdinaryKasparovCycle G A B _ _ _ _ _ _ _ _ _ _ _ _ α β _ _ _ _
    c c.continuous_module r ht μ _ _ _ _ hOrbit

omit [PartialOrder B] [StarOrderedRing B] [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar]
    [β.StronglyContinuous] [μ.InnerRegular] [SFinite μ] [SeparableSpace B] in
theorem smoothedCycle_orbit (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) :
    let d := c.haarSmoothedCycle μ w hw
    Continuous fun g : G => d.E.translate g d.operator :=
  c.continuous_haarSmoothedCycle_orbit μ w hw

def haarSmoothedOrdinaryKasparovCycle (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) :=
  descendNormContinuousCycle (c.haarSmoothedCycle μ w hw) μ (smoothedCycle_orbit c μ w hw)

opaque normalizedWeight : {w : Lp ℝ 1 μ // (∫ g, w g ∂μ) = 1} :=
  Classical.indefiniteDescription _ (LocallyCompact.exists_haarAveragingWeight μ)

def haarRegularDescendedCycle :=
  c.haarSmoothedOrdinaryKasparovCycle μ (normalizedWeight μ).val (normalizedWeight μ).property

end Bost.Analytic.ContinuousKasparovCycle
