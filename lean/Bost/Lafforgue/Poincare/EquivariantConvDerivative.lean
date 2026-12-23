module

public import Bost.Lafforgue.Poincare.EquivariantSmoothRegularizer

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem normalizedBump_conv_fderiv (φ : ContDiffBump (0:V)) {f : V → E} (hf : LocallyIntegrable f volume) (x : V) :
    fderiv ℝ (φ.normed (volume : Measure V) ⋆[lsmul ℝ ℝ,volume] f) x =
      ∫ y, (fderiv ℝ (φ.normed (volume : Measure V)) (x-y)).smulRight (f y) ∂volume := by
  rw [((φ.hasCompactSupport_normed (μ := (volume : Measure V))).hasFDerivAt_convolution_left (lsmul ℝ ℝ)
    (φ.contDiff_normed (μ := (volume : Measure V)) (n := 1)) hf x).fderiv,
    convolution_eq_swap]
  apply integral_congr_ae
  exact .of_forall fun y => ContinuousLinearMap.ext fun v => rfl

omit [CompleteSpace E] in
theorem normalizedBump_conv_fderiv_bound (φ : ContDiffBump (0:V)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : V → E) (x : V) (R : ℝ),
      LocallyIntegrable f volume → ‖x‖ ≤ R →
      ‖fderiv ℝ (φ.normed (volume : Measure V) ⋆[lsmul ℝ ℝ,volume] f) x‖ ≤
        D * ∫ y in Metric.closedBall (0:V) (R+φ.rOut), ‖f y‖ ∂volume := by
  let a := φ.normed (volume : Measure V)
  obtain ⟨D,hD⟩ := ((φ.contDiff_normed (μ := (volume : Measure V)) (n := 1)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((φ.hasCompactSupport_normed (μ := (volume : Measure V))).fderiv ℝ)
  refine ⟨|D|,abs_nonneg D,fun f x R hf hx => ?_⟩
  rw [normalizedBump_conv_fderiv φ hf x]
  let A := Metric.closedBall (0:V) (R+φ.rOut)
  let G := A.indicator (fun y => |D| *‖f y‖)
  have hG : Integrable G volume := (integrable_indicator_iff measurableSet_closedBall).2
    ((hf.integrableOn_isCompact (isCompact_closedBall _ _)).norm.const_mul |D|)
  have h := norm_integral_le_of_norm_le (f := fun y => (fderiv ℝ a (x-y)).smulRight (f y)) hG (.of_forall fun y => by
    by_cases hy : y ∈ A
    · change ‖(fderiv ℝ a (x-y)).smulRight (f y)‖ ≤ A.indicator (fun y => |D| *‖f y‖) y
      rw [Set.indicator_of_mem hy,norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right ((hD (x-y)).trans (le_abs_self _)) (norm_nonneg _)
    · have hy' : R+φ.rOut < ‖y‖ := lt_of_not_ge fun h => hy (mem_closedBall_zero_iff.2 h)
      have hh : φ.rOut < ‖x-y‖ := by
        have hxy := norm_sub_norm_le y x
        rw [norm_sub_rev] at hxy
        linarith
      have hzero : fderiv ℝ a (x-y) = 0 := fderiv_of_notMem_tsupport ℝ fun h => by
        have h1 : x-y ∈ Metric.closedBall (0:V) φ.rOut := by
          rw [← φ.tsupport_normed_eq (μ := (volume : Measure V))]
          exact h
        exact hh.not_ge (mem_closedBall_zero_iff.1 h1)
      rw [hzero,norm_smulRight_apply,norm_zero,zero_mul]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)) y)
  refine h.trans_eq ?_
  rw [show G = A.indicator (fun y => |D| *‖f y‖) from rfl,integral_indicator measurableSet_closedBall,integral_const_mul]

end Derivative

end Bost.Lafforgue
