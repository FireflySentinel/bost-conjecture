module

public import Bost.Almost.InducedCycleCompact
public import Bost.Almost.InducedAverageGrading

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap MeasureTheory MeasureTheory.Measure
open scoped BoundedContinuousFunction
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
local instance : StarModule ℂ (Induced K β) := inferInstance
attribute [local instance] fibreAdjointableStarRing fibreAdjointableStar

set_option backward.isDefEq.respectTransparency false

local notation "T" => inducedAverageAdjointable K c.E μ hK P c.operator
local notation "Γ" => inducedGrading K c
local notation "M" => inducedHilbertModule K c.E

omit [α.PreservesStar] in
theorem inducedAverage_adjointVal (h : star c.operator = c.operator) : (M).adjointVal T = (T).val := by
  let S := inducedAverageField K c.E μ hK P c.operator.val
  have hs : (M).IsAdjoint (T).val (T).val :=
    S.toCLM_isAdjoint S (fun g => inducedAverage_isAdjoint K c.E μ hK P c.operator.val c.operator.val
      (by simpa only [h] using c.E.hilbert.isAdjoint_star c.operator) g)
  exact ((M).isAdjoint_adjointVal T).unique hs

omit [α.PreservesStar] in
theorem inducedAverage_odd : Γ*T = -(T*Γ) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro g
  change c.grading.val (inducedAverageCLM K c.E μ hK P c.operator.val g (x.val g)) =
    -(inducedAverageCLM K c.E μ hK P c.operator.val g (c.grading.val (x.val g)))
  exact congrArg (fun S : c.E.hilbert.V →L[ℂ] c.E.hilbert.V => S (x.val g))
    (inducedAverageAt_odd K c.E μ hK P c.grading c.operator c.grading_equivariant c.operator_odd g)

variable [TopologicalSpace.SeparableSpace B]

def inducedCycle (hSelf : star c.operator = c.operator) : ContinuousKasparovCycle (inducedAction K α) (inducedAction K β) := by
  letI : IsClosed (K : Set G) := hK
  refine
    { E := inducedEquivariantModule K c.E
      countablyGenerated := inducedHilbert_countablyGenerated K c.E c.countablyGenerated
      grading := Γ
      grading_star := Subtype.ext (inducedGrading_adjointVal K c)
      grading_square := inducedGrading_square K c
      grading_equivariant := inducedGrading_equivariant K c
      representation := inducedRepresentation K c
      representation_star := inducedRepresentation_adjoint K c
      representation_bound := inducedRepresentation_norm K c
      representation_even := inducedRepresentation_even K c
      representation_equivariant := fun g a => inducedRepresentation_covariance K c a g
      operator := T
      operator_odd := inducedAverage_odd K c μ hK P
      compact_commutator := fun a => inducedAverage_commutatorCompact K c μ hK P a hSelf
      compact_square := inducedAverage_squareCompact K c μ hK P
      compact_adjoint := fun a => by
        change ((T).val-(M).adjointVal T)*inducedRepresentation K c a ∈ (M).compactOperators
        rw [inducedAverage_adjointVal K c μ hK P hSelf,sub_self,zero_mul]
        exact (M).compactOperators.zero_mem
      compact_equivariance := inducedAverage_equivarianceCompact K c μ hK P
      continuous_domain := inferInstance
      continuous_codomain := inferInstance
      continuous_module := inferInstance
      continuous_equivariance_defect := inducedAverage_equivarianceContinuous K c μ hK P }

end Bost.Lafforgue.Dirac
