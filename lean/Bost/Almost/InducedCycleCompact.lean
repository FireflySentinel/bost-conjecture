module

public import Bost.Almost.InducedLocalizedContinuity
public import Bost.Almost.InducedFieldContinuity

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


local notation "T" => inducedAverageField K c.E μ hK P c.operator.val
local notation "R[" a "]" => inducedRepresentationField K c a
local notation "F" => inducedAverageAdjointable K c.E μ hK P c.operator
local notation "M" => inducedHilbertModule K c.E
local notation "E" => inducedEquivariantModule K c.E

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace ↥K] [BorelSpace ↥K] [β.PreservesStar] in
theorem inducedRepresentationField_continuous (a : Induced K α) : Continuous R[a].operator :=
  (fibreRepresentation K c).continuous.comp (a:G →ᵇ A).continuous

omit [β.PreservesStar] in
theorem inducedAverage_commutator_bound (a : Induced K α) (g : G) :
    ‖((T).mul R[a]).operator g-(R[a].mul T).operator g‖ ≤ (2*‖c.operator.val‖)*‖(a:G →ᵇ A) g‖ := by
  have hT : ‖(T).operator g‖ ≤ ‖c.operator.val‖ := (T).norm_le g
  have hR : ‖R[a].operator g‖ ≤ ‖(a:G →ᵇ A) g‖ := c.representation_bound ((a:G →ᵇ A) g)
  calc
    _ ≤ ‖(T).operator g * R[a].operator g‖+‖R[a].operator g*(T).operator g‖ := norm_sub_le _ _
    _ ≤ ‖(T).operator g‖*‖R[a].operator g‖+‖R[a].operator g‖*‖(T).operator g‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ _ := by
      have h := mul_le_mul hT hR (norm_nonneg _) (norm_nonneg c.operator.val)
      rw [mul_comm ‖R[a].operator g‖]
      linarith

theorem inducedAverage_commutatorCompact (a : Induced K α) (hSelf : star c.operator = c.operator) :
    (F).val*inducedRepresentation K c a-inducedRepresentation K c a*(F).val ∈ (M).compactOperators := by
  let S := ((T).mul R[a]).sub (R[a].mul T)
  have hComp := (averagedFibre_commutatorContinuous K c μ hK P hSelf).comp
    (continuous_id.prodMk (a:G →ᵇ A).continuous)
  have hc : Continuous S.operator := hComp.congr (fun _ => rfl)
  have hk (g : G) : S.operator g ∈ c.E.hilbert.compactOperators :=
    averagedFibre_commutatorCompact K c μ hK P g ((a:G →ᵇ A) g) hSelf
  have hv : VanishesModulo K fun g => ‖S.operator g‖ :=
    ((a.vanishes).const_mul (2*‖c.operator.val‖) (by positivity) (fun _ => norm_nonneg _)).mono
      (inducedAverage_commutator_bound K c μ hK P a)
  have h := inducedOperator_compact K c.E μ hK S hc hk hv
  change (T).toCLM*R[a].toCLM-R[a].toCLM*(T).toCLM ∈ _
  simpa only [S,InducedOperatorField.sub_toCLM,InducedOperatorField.mul_toCLM] using h

theorem inducedAverage_squareCompact (a : Induced K α) :
    ((F).val*(F).val-1)*inducedRepresentation K c a ∈ (M).compactOperators := by
  let V := ((T).mul T).sub InducedOperatorField.identity
  let S := V.mul R[a]
  have hComp := (averagedFibre_squareContinuous K c μ hK P).comp (continuous_id.prodMk (a:G →ᵇ A).continuous)
  have hc : Continuous S.operator := hComp.congr (fun _ => rfl)
  have hk (g : G) : S.operator g ∈ c.E.hilbert.compactOperators :=
    averagedFibre_squareCompact K c μ hK P g ((a:G →ᵇ A) g)
  have hb (g : G) : ‖S.operator g‖ ≤ V.normBound*‖(a:G →ᵇ A) g‖ :=
    (norm_mul_le _ _).trans (mul_le_mul (V.norm_le g) (c.representation_bound _) (norm_nonneg _) V.normBound_nonneg)
  have hv : VanishesModulo K fun g => ‖S.operator g‖ :=
    ((a.vanishes).const_mul V.normBound V.normBound_nonneg (fun _ => norm_nonneg _)).mono hb
  have h := inducedOperator_compact K c.E μ hK S hc hk hv
  change ((T).toCLM*(T).toCLM-1)*R[a].toCLM ∈ _
  simpa only [S,V,InducedOperatorField.sub_toCLM,InducedOperatorField.mul_toCLM,InducedOperatorField.identity_toCLM] using h

local notation "D[" g "," a "]" => InducedOperatorField.mul (InducedOperatorField.sub (InducedOperatorField.translate T g) T) (inducedRepresentationField K c a)

omit [β.PreservesStar] in
theorem inducedAverage_equivariance_bound (g y : G) (a : Induced K α) :
    ‖D[g,a].operator y‖ ≤ (2*‖c.operator.val‖)*‖(a:G →ᵇ A) y‖ := by
  have hT : ‖(T).operator (g⁻¹*y)-(T).operator y‖ ≤ 2*‖c.operator.val‖ :=
    (norm_sub_le _ _).trans (by
      have h₁ : ‖(T).operator (g⁻¹*y)‖ ≤ ‖c.operator.val‖ := (T).norm_le _
      have h₂ : ‖(T).operator y‖ ≤ ‖c.operator.val‖ := (T).norm_le _
      linarith)
  exact (norm_mul_le _ _).trans (mul_le_mul hT (c.representation_bound _) (norm_nonneg _) (by positivity))

theorem inducedAverage_equivarianceCompact (g : G) (a : Induced K α) :
    ((E).translateMap g (F).val-(F).val)*inducedRepresentation K c a ∈ (M).compactOperators := by
  let S := D[g,a]
  have hComp := (averagedFibre_equivarianceContinuous K c μ hK P).comp
    ((continuous_const (y := g)).prodMk (continuous_id.prodMk (a:G →ᵇ A).continuous))
  have hc : Continuous S.operator := hComp.congr (fun _ => rfl)
  have hk (y : G) : S.operator y ∈ c.E.hilbert.compactOperators :=
    averagedFibre_equivarianceCompact K c μ hK P g y ((a:G →ᵇ A) y)
  have hv : VanishesModulo K fun y => ‖S.operator y‖ :=
    ((a.vanishes).const_mul (2*‖c.operator.val‖) (by positivity) (fun _ => norm_nonneg _)).mono
      (fun y => inducedAverage_equivariance_bound K c μ hK P g y a)
  have h := inducedOperator_compact K c.E μ hK S hc hk hv
  change ((E).translateMap g (T).toCLM-(T).toCLM)*R[a].toCLM ∈ _
  simpa only [S,InducedOperatorField.sub_toCLM,InducedOperatorField.mul_toCLM,InducedOperatorField.translate_toCLM] using h

theorem inducedAverage_equivarianceContinuous (a : Induced K α) :
    Continuous fun g : G => ((E).translateMap g (F).val-(F).val)*inducedRepresentation K c a := by
  have hComp := (averagedFibre_equivarianceContinuous K c μ hK P).comp
      ((continuous_fst : Continuous (Prod.fst : G × G → G)).prodMk (continuous_snd.prodMk ((a:G →ᵇ A).continuous.comp continuous_snd)))
  have hc : Continuous fun z : G × G => D[z.1,a].operator z.2 := hComp.congr (fun _ => rfl)
  have hv : VanishesModulo K fun y => (2*‖c.operator.val‖)*‖(a:G →ᵇ A) y‖ :=
    (a.vanishes).const_mul (2*‖c.operator.val‖) (by positivity) (fun _ => norm_nonneg _)
  have h := InducedOperatorField.continuous_toCLM_of_vanishing (fun g => D[g,a]) hc _ hv
    (fun g y => inducedAverage_equivariance_bound K c μ hK P g y a)
  change Continuous fun g : G => ((E).translateMap g (T).toCLM-(T).toCLM)*R[a].toCLM
  simpa only [InducedOperatorField.sub_toCLM,InducedOperatorField.mul_toCLM,InducedOperatorField.translate_toCLM] using h

end Bost.Lafforgue.Dirac
