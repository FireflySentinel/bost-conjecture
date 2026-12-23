module

public import Bost.LocallyCompact.HaarKasparovReducedFiberData

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped unitInterval

namespace Bost.Analytic.KasparovFiberEvaluation

open LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
    {P : KasparovCycle α (sectionAction (J := I) β)} {t : I} {c : KasparovCycle α β}
    (e : KasparovFiberEvaluation P t c) [P.E.StronglyContinuous] [c.E.StronglyContinuous]
    [NormedSpace ℝ P.E.hilbert.V] [IsScalarTower ℝ ℂ P.E.hilbert.V]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

attribute [local instance] reducedFiberPathOrder reducedFiberPathStarOrder
attribute [local instance] reducedFiberSourceCStar reducedFiberTargetCStar

local notation "J" => EquivariantHilbertModule.haarCanonicalRectangularVector P.E μ
local notation "J₀" => EquivariantHilbertModule.haarCanonicalRectangularVector c.E μ
local notation "Ψ" => haarReducedFiberEvaluation (P := P) (c := c) e μ

set_option backward.isDefEq.respectTransparency false

theorem denseRange_haarReducedFiberEvaluation : DenseRange ((Ψ)) := by
  have hDense := (EquivariantHilbertModule.denseRange_haarCanonicalRectangularVector c.E μ).comp (e.denseRange_haarL1Map μ) (J₀).continuous
  refine Dense.mono ?_ hDense
  rintro _ ⟨x, rfl⟩
  exact ⟨(J) x, e.haarReducedFiberEvaluation_apply μ x⟩

end Bost.Analytic.KasparovFiberEvaluation
