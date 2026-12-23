module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarDescendedFiberCoefficients
public import Bost.LocallyCompact.HaarDescendedFiberOperators
public import Bost.LocallyCompact.HaarDescendedFiberRepresentation
public import Bost.LocallyCompact.HaarFiberEvaluationOfIdentifications
public import Bost.LocallyCompact.HaarDescendedFiberGradingData
public import Bost.LocallyCompact.HaarDescendedFiberOperatorData
public import Bost.LocallyCompact.HaarDescendedFiberRepresentationData

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped unitInterval Bost.LocallyCompact

namespace Bost.Analytic.KasparovFiberEvaluation

open LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    {P : ContinuousKasparovCycle α (sectionAction (J := I) β)} {t : I} {c : ContinuousKasparovCycle α β}
    (e : KasparovFiberEvaluation P.toKasparovCycle t c.toKasparovCycle)
    [P.E.StronglyContinuous] [c.E.StronglyContinuous]
    [NormedSpace ℝ P.E.hilbert.V] [IsScalarTower ℝ ℂ P.E.hilbert.V]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (hP : Continuous fun g : G => P.E.translate g P.operator)
    (hc : Continuous fun g : G => c.E.translate g c.operator)

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


attribute [local instance] reducedFiberPathOrder reducedFiberPathStarOrder
attribute [local instance] reducedFiberSourceCStar reducedFiberTargetCStar
local instance : SeparableSpace C(I, B) := separableSpace_pathCoefficients

attribute [local instance] cstarRing_starSubalgebra

local notation "Aᵣ" => UniversalReducedHaarCrossedProduct α μ
local notation "Bᵣ" => UniversalReducedHaarCrossedProduct β μ
local notation "Q" => sectionAction (J := I) β

local instance : ContinuousStar ↥(Bᵣ) := continuousStar_universalReducedHaarCrossedProduct β μ

local notation "D" => P.haarUniversalOrdinaryKasparovCycle μ hP
local notation "D₀" => c.haarUniversalOrdinaryKasparovCycle μ hc
local notation "M₀" => EquivariantHilbertModule.haarCanonicalRectangularModule P.E μ
local notation "N₀" => EquivariantHilbertModule.haarCanonicalRectangularModule c.E μ
local notation "ε" => reducedHaarPathEquiv β μ
local notation "J" => P.E.haarCanonicalRectangularVector μ
local notation "J₀" => c.E.haarCanonicalRectangularVector μ
local notation "F" => e.haarReducedFiberEvaluation μ
local notation "ev" => universalReducedHaarMap μ (sectionEvaluationStarHom (𝕜 := ℂ) t)
  (sectionEvaluationStarHom_equivariant β t)

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] EquivariantHilbertModule.haarCanonicalRectangularModule

def haarDescendedFiberEvaluation :
    KasparovFiberEvaluation (canonicalDescendedPathCycle (P := P) μ hP) t (D₀) :=
  KasparovFiberEvaluation.ofIdentifications (D) (D₀) (ε) (fun _ _ => by ext t; rfl) t
    (P.haarUniversalOrdinaryKasparovCycle_hilbert_eq μ hP)
    (c.haarUniversalOrdinaryKasparovCycle_hilbert_eq μ hc)
    (F) (e.denseRange_haarReducedFiberEvaluation μ) (e.canonicalDescendedFiber_right μ)
    (e.canonicalDescendedFiber_inner μ)
    (e.descendedFiberGradingData μ hP hc) (e.descendedFiberRepresentationData μ hP hc)
    (e.descendedFiberOperatorData μ hP hc)
    (canonicalDescendedPathCycle_eq_changeCoefficients μ hP)

end Bost.Analytic.KasparovFiberEvaluation
