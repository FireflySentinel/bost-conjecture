module

public import Bost.Almost.InducedPerturbation

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap MeasureTheory MeasureTheory.Measure
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (K : Subgroup G)
    [MeasurableSpace K] [BorelSpace K]
    {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ K A} {β : IsometricAction ℂ K B} [α.PreservesStar] [β.PreservesStar]
    (c : ContinuousKasparovCycle α β)
    (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G)) (P : InducedCutoffPartition K μ hK)

local instance : c.E.StronglyContinuous := c.continuous_module

local instance fibreAdjointableStarRing : StarRing c.E.hilbert.adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable c.E.hilbert

local instance fibreAdjointableStar : Star c.E.hilbert.adjointable :=
  (fibreAdjointableStarRing (c := c)).toStar

set_option backward.isDefEq.respectTransparency false

abbrev averagedFibreOperator (g : G) : c.E.hilbert.adjointable :=
  inducedAverageAt K c.E μ hK P c.operator g

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedFibreOperator_star (g : G) (h : star c.operator = c.operator) :
    star (averagedFibreOperator K c μ hK P g) = averagedFibreOperator K c μ hK P g :=
  inducedAverageAt_star K c.E μ hK P c.operator h g

abbrev averagedFibreDifference (g : G) : c.E.hilbert.adjointable :=
  averagedFibreOperator K c μ hK P g-c.operator

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedFibreDifference_star (g : G) (h : star c.operator = c.operator) :
    star (averagedFibreDifference K c μ hK P g) = averagedFibreDifference K c μ hK P g := by
  change star (averagedFibreOperator K c μ hK P g-c.operator) = _
  rw [star_sub,averagedFibreOperator_star K c μ hK P g h,h]

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedFibreDifference_rightCompact (g : G) (a : A) :
    (averagedFibreDifference K c μ hK P g).val*c.representation a ∈ c.E.hilbert.compactOperators := by
  change (inducedAverageCLM K c.E μ hK P c.operator.val g-c.operator.val)*c.representation a ∈ _
  rw [← averagedFibreDefect_eq K c μ hK P g a]
  exact (averagedFibreDefect K c μ hK P g a).property

abbrev fibreRepresentationAdjointable (a : A) : c.E.hilbert.adjointable :=
  ⟨c.representation a,c.representation (star a),c.representation_star a⟩

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace ↥K] [BorelSpace ↥K] [α.PreservesStar] [β.PreservesStar] in
theorem fibreRepresentationAdjointable_star (a : A) :
    star (fibreRepresentationAdjointable K c a) = fibreRepresentationAdjointable K c (star a) := by
  apply Subtype.ext
  exact (c.E.hilbert.isAdjoint_star (fibreRepresentationAdjointable K c a)).unique (c.representation_star a)

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedFibreDifference_leftCompact (g : G) (a : A) (h : star c.operator = c.operator) :
    c.representation a*(averagedFibreDifference K c μ hK P g).val ∈ c.E.hilbert.compactOperators := by
  apply c.E.hilbert.compact_mul_adjoint (D := averagedFibreDifference K c μ hK P g)
    (R := fibreRepresentationAdjointable K c a) (averagedFibreDifference_star K c μ hK P g h)
  rw [fibreRepresentationAdjointable_star K c]
  exact averagedFibreDifference_rightCompact K c μ hK P g (star a)

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedFibre_commutatorCompact (g : G) (a : A) (h : star c.operator = c.operator) :
    (averagedFibreOperator K c μ hK P g).val*c.representation a-
      c.representation a*(averagedFibreOperator K c μ hK P g).val ∈ c.E.hilbert.compactOperators :=
  c.E.hilbert.compact_perturb_commutator (averagedFibreOperator K c μ hK P g) c.operator (fibreRepresentationAdjointable K c a)
    (c.compact_commutator a) (averagedFibreDifference_rightCompact K c μ hK P g a)
    (averagedFibreDifference_leftCompact K c μ hK P g a h)

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedFibre_squareCompact (g : G) (a : A) :
    ((averagedFibreOperator K c μ hK P g).val*(averagedFibreOperator K c μ hK P g).val-1)*
      c.representation a ∈ c.E.hilbert.compactOperators :=
  c.E.hilbert.compact_perturb_square (averagedFibreOperator K c μ hK P g) c.operator (fibreRepresentationAdjointable K c a)
    (c.compact_commutator a) (c.compact_square a) (averagedFibreDifference_rightCompact K c μ hK P g a)

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedFibre_equivarianceCompact (g y : G) (a : A) :
    ((averagedFibreOperator K c μ hK P (g⁻¹*y)).val-(averagedFibreOperator K c μ hK P y).val)*
      c.representation a ∈ c.E.hilbert.compactOperators := by
  have he : ((averagedFibreOperator K c μ hK P (g⁻¹*y)).val-(averagedFibreOperator K c μ hK P y).val)*c.representation a =
      (averagedFibreDifference K c μ hK P (g⁻¹*y)).val*c.representation a-
      (averagedFibreDifference K c μ hK P y).val*c.representation a := by
    change (_-_)*_ = (_-c.operator.val)*_-(_-c.operator.val)*_
    noncomm_ring
  rw [he]
  exact c.E.hilbert.compactOperators.sub_mem (averagedFibreDifference_rightCompact K c μ hK P _ a)
    (averagedFibreDifference_rightCompact K c μ hK P _ a)

end Bost.Lafforgue.Dirac
