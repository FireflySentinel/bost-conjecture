module

public import Bost.LocallyCompact.HaarKasparovReducedFiberCoefficientMap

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

local notation "Q" => sectionAction (J := I) β
local notation "M₀" => EquivariantHilbertModule.haarCanonicalRectangularModule P.E μ
local notation "N₀" => EquivariantHilbertModule.haarCanonicalRectangularModule c.E μ
attribute [local instance] reducedFiberSourceCStar reducedFiberTargetCStar

local notation "eval" => universalReducedHaarMap μ (sectionEvaluationStarHom (𝕜 := ℂ) (B := B) t)
  (sectionEvaluationStarHom_equivariant β t)

set_option backward.isDefEq.respectTransparency false

local notation "Ψ" => haarReducedFiberEvaluation (P := P) (c := c) e μ

theorem haarReducedFiberEvaluation_right : IsRightSemilinear (M := (M₀)) (N := (N₀)) (Ψ) (eval) :=
  (e.haarReducedFiber_coefficientMap μ).right

end Bost.Analytic.KasparovFiberEvaluation
