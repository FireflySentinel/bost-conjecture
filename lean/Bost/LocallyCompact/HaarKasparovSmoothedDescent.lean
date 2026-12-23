module

public import Bost.LocallyCompact.KasparovAveragingCompact
public import Bost.LocallyCompact.HaarLinkingDescentOperator

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace Bost.Analytic.ContinuousKasparovCycle

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [β.PreservesStar] [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

def haarDescendSmoothedOperator (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) :=
  c.E.haarDescendAdjointable μ (c.haarSmoothedCycle μ w hw).operator
    (c.continuous_haarSmoothedCycle_orbit μ w hw)

end Bost.Analytic.ContinuousKasparovCycle
