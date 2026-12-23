module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarCanonicalDescentFormulas
public import Bost.LocallyCompact.HaarDescendedFiberRepresentationDense
public import Bost.LocallyCompact.HaarKasparovFiberOperator
public import Bost.LocallyCompact.HaarKasparovReducedFiber
public import Bost.LocallyCompact.HaarDescendedPathCycle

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
local notation "D" => P.haarUniversalOrdinaryKasparovCycle μ hP
local notation "D₀" => c.haarUniversalOrdinaryKasparovCycle μ hc
local notation "M₀" => EquivariantHilbertModule.haarCanonicalRectangularModule P.E μ
local notation "N₀" => EquivariantHilbertModule.haarCanonicalRectangularModule c.E μ
local notation "F" => e.haarReducedFiberEvaluation μ

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] EquivariantHilbertModule.haarCanonicalRectangularModule

theorem canonicalDescendedFiber_representation (a : ↥(Aᵣ)) :
    IntertwinesRepresentationsAt (M := (M₀)) (N := (N₀)) (F) (P.haarCanonicalDescendedRepresentation μ hP)
      (c.haarCanonicalDescendedRepresentation μ hc) a :=
  intertwinesRepresentationsAt_of_dense (e.canonicalDescendedFiber_representation_dense μ hP hc)
    (denseRange_universalRegularHaarComparison α μ) (P.haarCanonicalDescendedRepresentation_bound μ hP)
    (c.haarCanonicalDescendedRepresentation_bound μ hc) a

end Bost.Analytic.KasparovFiberEvaluation
