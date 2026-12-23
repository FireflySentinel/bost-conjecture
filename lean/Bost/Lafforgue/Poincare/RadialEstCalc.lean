module

public import Bost.Lafforgue.Poincare.RadialDet
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

theorem lintegral_mul_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ}
    (hp : 1 < p) {u w : α → ℝ≥0∞} (hu : AEMeasurable u μ) (hw : AEMeasurable w μ) :
    (∫⁻ a, u a * w a ∂μ) ^ p ≤ (∫⁻ a, u a ^ p * w a ∂μ) * (∫⁻ a, w a ∂μ) ^ (p - 1) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hsum : 1 / p + 1 / q = 1 := by simpa using hpq.one_div_add_one_div
  have hfg : ∀ a, u a * w a = u a * w a ^ (1 / p) * w a ^ (1 / q) := by
    intro a
    rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hsum,
      ENNReal.rpow_one]
  have hfp : ∀ a, (u a * w a ^ (1 / p)) ^ p = u a ^ p * w a := by
    intro a
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  have hgq : ∀ a, (w a ^ (1 / q)) ^ q = w a := by
    intro a
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hf1 : AEMeasurable (fun a => u a * w a ^ (1 / p)) μ := hu.mul (hw.pow_const _)
  have hg1 : AEMeasurable (fun a => w a ^ (1 / q)) μ := hw.pow_const _
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf1 hg1
  simp only [Pi.mul_apply, hfp, hgq] at hH
  simp_rw [hfg]
  calc (∫⁻ a, u a * w a ^ (1 / p) * w a ^ (1 / q) ∂μ) ^ p
      ≤ ((∫⁻ a, u a ^ p * w a ∂μ) ^ (1 / p) * (∫⁻ a, w a ∂μ) ^ (1 / q)) ^ p :=
        ENNReal.rpow_le_rpow hH hp0.le
    _ = (∫⁻ a, u a ^ p * w a ∂μ) * (∫⁻ a, w a ∂μ) ^ (p - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        congr 2
        rw [one_div, ← div_eq_inv_mul, hpq.div_conj_eq_sub_one]

theorem lintegral_exp_weight_le (ρ ε : ℝ) (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (ρ * Real.exp (-(ε * ρ * (1 - t)))) ≤
      ENNReal.ofReal (1 / ε) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => Real.exp (-(ε * ρ * (1 - t))) / ε)
      (ρ * Real.exp (-(ε * ρ * (1 - t)))) t := by
    intro t _
    have e : (fun t : ℝ => -(ε * ρ * (1 - t))) = fun t => ε * ρ * t - ε * ρ := by
      funext t
      ring
    have h1 : HasDerivAt (fun t : ℝ => -(ε * ρ * (1 - t))) (ε * ρ) t := by
      rw [e]
      simpa using ((hasDerivAt_id t).const_mul (ε * ρ)).sub_const (ε * ρ)
    refine (h1.exp.div_const ε).congr_deriv ?_
    field_simp
  have hcont : Continuous fun t : ℝ => ρ * Real.exp (-(ε * ρ * (1 - t))) := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le zero_le_one, hFTC]
    apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ Real.exp (-(ε * ρ * (1 - 0))) / ε := by positivity
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero] at this ⊢
    linarith
  · exact (hcont.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  · filter_upwards with t
    positivity

theorem lintegral_sing_weight_le (ρ δ : ℝ) (hρ : 0 ≤ ρ) (hδ : 0 < δ) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (ρ * (t ^ 2)⁻¹ * Real.exp (-(δ * ρ * (t⁻¹ - 1)))) ≤
      ENNReal.ofReal (1 / δ) := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simp
  set g : ℝ → ℝ := fun t => ρ * (t ^ 2)⁻¹ * Real.exp (-(δ * ρ * (t⁻¹ - 1))) with hg
  set G : ℝ → ℝ := fun t => if t ≤ 0 then 0 else Real.exp (-(δ * ρ * (t⁻¹ - 1))) / δ with hG
  have hform : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun t => Real.exp (-(δ * ρ * (t⁻¹ - 1))) / δ) (g t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => -(δ * ρ * (t⁻¹ - 1))) (δ * ρ * (t ^ 2)⁻¹) t :=
      (((hasDerivAt_inv ht.ne').sub_const 1).const_mul (δ * ρ)).neg.congr_deriv (by ring)
    refine (h1.exp.div_const δ).congr_deriv ?_
    simp only [hg]
    field_simp
  have hGeq : ∀ t : ℝ, 0 < t → G =ᶠ[𝓝 t] fun t => Real.exp (-(δ * ρ * (t⁻¹ - 1))) / δ := by
    intro t ht
    filter_upwards [lt_mem_nhds ht] with u hu
    simp [hG, not_le.2 hu]
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G (g t) t := fun t ht =>
    (hform t ht.1).congr_of_eventuallyEq (hGeq t ht.1)
  have hcont : ContinuousOn G (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | htpos
    · have hlim : Tendsto (fun t : ℝ => Real.exp (-(δ * ρ * (t⁻¹ - 1))) / δ) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun t : ℝ => δ * ρ * (t⁻¹ - 1)) (𝓝[>] 0) atTop := by
          refine Tendsto.const_mul_atTop (by positivity) ?_
          simpa [sub_eq_add_neg] using
            tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_inv_nhdsGT_zero
        have h3 := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h2)).div_const δ
        simpa [Function.comp_def] using h3
      have hw : ContinuousWithinAt G (Ioi 0) 0 := by
        have hG0 : G 0 = 0 := by simp [hG]
        rw [ContinuousWithinAt, hG0]
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        simp [hG, not_le.2 (show (0 : ℝ) < u from hu)]
      exact (continuousWithinAt_Ioi_iff_Ici.1 hw).mono Icc_subset_Ici_self
    · exact ((hform t htpos).continuousAt.congr_of_eventuallyEq (hGeq t htpos)).continuousWithinAt
  have hnn : ∀ t, 0 ≤ g t := fun t => by simp only [hg]; positivity
  have hint : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv fun t _ => hnn t)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  have hG1 : G 1 = 1 / δ := by simp [hG]
  have hG0 : G 0 = 0 := by simp [hG]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le zero_le_one, hFTC, hG1, hG0, sub_zero]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint
  · filter_upwards with t
    exact hnn t

theorem sinh_le_mul_sinh (b X Y : ℝ) (hb : 0 < b) (hY : b ≤ Y) :
    Real.sinh X ≤ (1 - Real.exp (-(2 * b)))⁻¹ * Real.exp (X - Y) * Real.sinh Y := by
  have hY0 : 0 < Y := hb.trans_le hY
  have he : Real.exp (-(2 * b)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpos : 0 < 1 - Real.exp (-(2 * b)) := by linarith
  have h1 : Real.sinh X ≤ Real.exp X / 2 := by
    rw [Real.sinh_eq]
    have := Real.exp_pos (-X)
    linarith
  have h2 : Real.exp Y * (1 - Real.exp (-(2 * b))) / 2 ≤ Real.sinh Y := by
    rw [Real.sinh_eq]
    have h3 : Real.exp (-Y) ≤ Real.exp Y * Real.exp (-(2 * b)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    nlinarith
  have h4 : (1 - Real.exp (-(2 * b)))⁻¹ * Real.exp (X - Y) *
      (Real.exp Y * (1 - Real.exp (-(2 * b))) / 2) = Real.exp X / 2 := by
    rw [Real.exp_sub]
    field_simp
  calc Real.sinh X ≤ Real.exp X / 2 := h1
    _ = (1 - Real.exp (-(2 * b)))⁻¹ * Real.exp (X - Y) *
          (Real.exp Y * (1 - Real.exp (-(2 * b))) / 2) := h4.symm
    _ ≤ (1 - Real.exp (-(2 * b)))⁻¹ * Real.exp (X - Y) * Real.sinh Y :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

theorem rpow_le_max_one {x : ℝ≥0∞} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : x ^ r ≤ max 1 x := by
  rcases le_total x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx hr0).trans (le_max_left _ _)
  · calc x ^ r ≤ x ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hx hr1
      _ = x := ENNReal.rpow_one x
      _ ≤ max 1 x := le_max_right _ _

end Bost.Lafforgue
