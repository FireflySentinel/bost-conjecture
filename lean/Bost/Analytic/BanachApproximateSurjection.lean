module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section
open Filter Topology
open scoped BigOperators

namespace Bost.Analytic

variable {𝕜 E F : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [CompleteSpace E]

theorem exists_preimage_of_approx (T : E →L[𝕜] F) (h : ∀ y, ∃ x, ‖x‖ ≤ ‖y‖ ∧ ‖y - T x‖ ≤ 1 / 2 * ‖y‖)
    (y : F) : ∃ x, T x = y ∧ ‖x‖ ≤ 2 * ‖y‖ := by
  choose v hv using h
  let r (z : F) := z - T (v z)
  let R (n : ℕ) := r^[n] y
  let u (n : ℕ) := v (R n)
  have hRstep (n : ℕ) : R (n + 1) = R n - T (u n) := by
    exact Function.iterate_succ_apply' r n y
  have hR (n : ℕ) : ‖R n‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
    induction n with
    | zero => simp [R]
    | succ n ih =>
      rw [hRstep n]
      calc
        _ ≤ 1 / 2 * ‖R n‖ := (hv (R n)).2
        _ ≤ 1 / 2 * ((1 / 2 : ℝ) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (1 / 2 : ℝ) ^ (n + 1) * ‖y‖ := by rw [pow_succ']; ring
  have hu (n : ℕ) : ‖u n‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := (hv (R n)).1.trans (hR n)
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖y‖) := summable_geometric_two.mul_right _
  have hnorm : Summable fun n => ‖u n‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu hgeom
  have hs : Summable u := hnorm.of_norm
  let x := ∑' n, u n
  have hxnorm : ‖x‖ ≤ 2 * ‖y‖ := calc
    _ ≤ ∑' n, ‖u n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, (1 / 2 : ℝ) ^ n * ‖y‖ := hnorm.tsum_le_tsum hu hgeom
    _ = _ := by rw [tsum_mul_right, tsum_geometric_two]
  have hpartial (n : ℕ) : T (∑ i ∈ Finset.range n, u i) = y - R n := by
    induction n with
    | zero => simp [R]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, hRstep n]
      abel
  have hzero : Tendsto R atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hc : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖y‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
          (show (1 / 2 : ℝ) < 1 by norm_num)).mul_const ‖y‖
    exact squeeze_zero (fun _ => norm_nonneg _) hR hc
  have hx : Tendsto (fun n => T (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (T x)) :=
    (T.continuous.tendsto x).comp hs.hasSum.tendsto_sum_nat
  have hy : Tendsto (fun n => T (∑ i ∈ Finset.range n, u i)) atTop (𝓝 y) := by
    simpa only [hpartial, sub_zero] using tendsto_const_nhds.sub hzero
  exact ⟨x, tendsto_nhds_unique hx hy, hxnorm⟩

end Bost.Analytic
