module

public import Bost.LocallyCompact.HaarCanonicalDescentFormulas

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact EquivariantHilbertModule

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] [SeparableSpace B]
    (hF : Continuous fun g : G => c.E.translate g c.operator)

local notation "M" => haarCanonicalRectangularModule c.E μ
local notation "J" => EquivariantHilbertModule.haarCanonicalRectangularVector c.E μ

attribute [local instance] cstarRing_starSubalgebra

set_option backward.isDefEq.respectTransparency false

def haarCanonicalDescendedRepresentation :
    UniversalReducedHaarCrossedProduct α μ →ₙₐ[ℂ] ((M).V →L[ℂ] (M).V) :=
  (c.haarUniversalOrdinaryKasparovCycle μ hF).representation

theorem haarCanonicalDescendedRepresentation_bound (a : UniversalReducedHaarCrossedProduct α μ) :
    ‖c.haarCanonicalDescendedRepresentation μ hF a‖ ≤ ‖a‖ :=
  (c.haarUniversalOrdinaryKasparovCycle μ hF).representation_bound a

theorem haarCanonicalDescendedRepresentation_haar (f : HaarCrossedProduct α μ) (x : Lp c.E.hilbert.V 1 μ) :
    c.haarCanonicalDescendedRepresentation μ hF (universalRegularHaarComparison α μ f) ((J) x) =
      (J) (c.haarL1Left μ f x) :=
  c.haarUniversalOrdinaryKasparovCycle_representation_haar μ hF f x

theorem haarCanonicalDescendedRepresentation_heq :
    HEq (c.haarUniversalOrdinaryKasparovCycle μ hF).representation (c.haarCanonicalDescendedRepresentation μ hF) :=
  HEq.rfl

theorem haarUniversalOrdinaryKasparovCycle_grading_heq :
    HEq (c.haarUniversalOrdinaryKasparovCycle μ hF).grading (c.E.haarCanonicalDescendedAdjointable μ c.grading
      (c.E.mem_normContinuousEndomorphisms_of_fixed c.grading_equivariant)) :=
  heq_of_eq (c.haarUniversalOrdinaryKasparovCycle_grading_eq μ hF)

theorem haarUniversalOrdinaryKasparovCycle_operator_heq :
    HEq (c.haarUniversalOrdinaryKasparovCycle μ hF).operator
      (c.E.haarCanonicalDescendedAdjointable μ c.operator hF) :=
  heq_of_eq (c.haarUniversalOrdinaryKasparovCycle_operator_eq μ hF)

end Bost.Analytic.ContinuousKasparovCycle
