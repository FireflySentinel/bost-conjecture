module

public import Bost.Almost.InducedCycleFibre
public import Bost.Almost.CompactFieldProduct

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
attribute [local instance] fibreAdjointableStarRing fibreAdjointableStar

local instance averagedFibreContinuousStar : ContinuousStar c.E.hilbert.adjointable :=
  c.E.hilbert.adjointableContinuousStar

set_option backward.isDefEq.respectTransparency false

local notation "S" => averagedFibreOperator K c μ hK P
local notation "D" => averagedFibreDifference K c μ hK P
local notation "F" => c.operator
local notation "R" => fibreRepresentation K c

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedDifference_rightContinuous : Continuous fun z : G × A => (D z.1).val*c.representation z.2 := by
  have h := continuous_subtype_val.comp (averagedFibreDefect_continuous K c μ hK P)
  exact h.congr fun z => averagedFibreDefect_eq K c μ hK P z.1 z.2

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedDifference_leftContinuous (hSelf : star F = F) :
    Continuous fun z : G × A => c.representation z.2*(D z.1).val := by
  let T (z : G × A) : c.E.hilbert.adjointable := D z.1 * fibreRepresentationAdjointable K c (star z.2)
  have hTval : Continuous fun z => (T z).val := (averagedDifference_rightContinuous K c μ hK P).comp
    (continuous_fst.prodMk (continuous_star.comp continuous_snd))
  have hT : Continuous T := hTval.subtype_mk _
  have hS : Continuous fun z => (star (T z)).val := continuous_subtype_val.comp (continuous_star.comp hT)
  refine hS.congr fun z => ?_
  change (star (D z.1 * fibreRepresentationAdjointable K c (star z.2))).val = _
  rw [star_mul,averagedFibreDifference_star K c μ hK P z.1 hSelf,fibreRepresentationAdjointable_star K c,star_star]
  rfl

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedFibre_commutatorContinuous (hSelf : star F = F) :
    Continuous fun z : G × A => (S z.1).val*c.representation z.2-c.representation z.2*(S z.1).val := by
  have hR := (R).continuous.comp (continuous_snd : Continuous (Prod.snd : G × A → A))
  have hC : Continuous fun z : G × A => (F).val*c.representation z.2-c.representation z.2*(F).val :=
    (continuous_const.mul hR).sub (hR.mul continuous_const)
  have hc := hC.add ((averagedDifference_rightContinuous K c μ hK P).sub (averagedDifference_leftContinuous K c μ hK P hSelf))
  refine hc.congr fun z => ?_
  change _+(((S z.1).val-(F).val)*c.representation z.2-c.representation z.2*((S z.1).val-(F).val)) = _
  noncomm_ring

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedFibre_squareContinuous :
    Continuous fun z : G × A => ((S z.1).val*(S z.1).val-1)*c.representation z.2 := by
  have hR := (R).continuous.comp (continuous_snd : Continuous (Prod.snd : G × A → A))
  have hC : Continuous fun z : G × A => (F).val*c.representation z.2-c.representation z.2*(F).val :=
    (continuous_const.mul hR).sub (hR.mul continuous_const)
  have hQ : Continuous fun z : G × A => ((F).val*(F).val-1)*c.representation z.2 := continuous_const.mul hR
  have hDc := averagedDifference_rightContinuous K c μ hK P
  have hStrong (x : c.E.hilbert.V) : Continuous fun z : G × A => (S z.1).val x :=
    (inducedAverageCLM_continuous K c.E μ hK P (F).val).comp (continuous_fst.prodMk continuous_const)
  have hBound (z : G × A) : ‖S z.1‖ ≤ ‖(F).val‖ := (inducedAverageField K c.E μ hK P (F).val).norm_le _
  have h1 := c.E.hilbert.continuous_compact_field_mul_left (fun z : G × A => S z.1) (norm_nonneg _) hBound hStrong
    (fun z => (D z.1).val*c.representation z.2) (fun z => averagedFibreDifference_rightCompact K c μ hK P z.1 z.2) hDc
  have hStrongD (x : c.E.hilbert.V) : Continuous fun z : G × A => (D z.1).val x := (hStrong x).sub continuous_const
  have hBoundD (z : G × A) : ‖D z.1‖ ≤ 2*‖(F).val‖ := by
    have h := hBound z
    change ‖(S z.1).val‖ ≤ ‖(F).val‖ at h
    change ‖(S z.1).val-(F).val‖ ≤ _
    exact (norm_sub_le _ _).trans (by linarith)
  have h2 := c.E.hilbert.continuous_compact_field_mul_left (fun z : G × A => D z.1) (by positivity) hBoundD hStrongD
    (fun z => (F).val*c.representation z.2-c.representation z.2*(F).val) (fun z => c.compact_commutator z.2) hC
  have h3 := hDc.mul (continuous_const (y := (F).val))
  have hc := (hQ.add h1).add (h2.add h3)
  refine hc.congr fun z => ?_
  change _+(S z.1).val*(((S z.1).val-(F).val)*c.representation z.2)+
    (((S z.1).val-(F).val)*((F).val*c.representation z.2-c.representation z.2*(F).val)+(((S z.1).val-(F).val)*c.representation z.2)*(F).val) = _
  noncomm_ring

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedFibre_equivarianceContinuous : Continuous fun z : G × G × A =>
    ((S (z.1⁻¹*z.2.1)).val-(S z.2.1).val)*c.representation z.2.2 := by
  have h := averagedDifference_rightContinuous K c μ hK P
  have hc := (h.comp ((continuous_fst.inv.mul (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))).sub (h.comp continuous_snd)
  refine hc.congr fun z => ?_
  change ((S (z.1⁻¹*z.2.1)).val-(F).val)*c.representation z.2.2-((S z.2.1).val-(F).val)*c.representation z.2.2 = _
  noncomm_ring

end Bost.Lafforgue.Dirac
