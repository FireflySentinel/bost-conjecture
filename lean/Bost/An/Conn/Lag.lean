import Bost.An.Conn.Profile

/-!
# The lag kernel
-/

open scoped BigOperators ContDiff Convolution
open MeasureTheory Set

noncomputable section

namespace Bost.An.Cn

theorem rho_eq_conv : rho = mu ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mu := by
  ext t; rw [convolution_def]; rfl

theorem rho_smooth {n : ℕ∞} : ContDiff ℝ n rho := by
  rw [rho_eq_conv]
  exact mu_supp.contDiff_convolution_left _ mu_smooth mu_cont.locallyIntegrable

@[fun_prop] theorem rho_cont : Continuous rho := (rho_smooth (n := 0)).continuous

theorem rho_nonneg (t : ℝ) : 0 ≤ rho t :=
  integral_nonneg fun _ => mul_nonneg (mu_nonneg _) (mu_nonneg _)

theorem rho_even (t : ℝ) : rho (-t) = rho t := by
  unfold rho
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show mu (-x) * mu (-t - -x) = mu x * mu (t - x)
  rw [mu_even, ← mu_even (t - x)]
  ring_nf

theorem rho_zero {t : ℝ} (ht : 2 ≤ |t|) : rho t = 0 := by
  unfold rho
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  show mu x * mu (t - x) = 0
  rcases le_or_gt 1 |x| with hx | hx
  · rw [mu_zero hx, zero_mul]
  · rw [mu_zero (x := t - x), mul_zero]
    have := abs_sub_abs_le_abs_sub t x
    linarith

theorem rho_supp : HasCompactSupport rho := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2)) fun x hx => rho_zero ?_
  by_contra h
  push Not at h
  exact hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩

theorem mu_integrable : Integrable mu := mu_cont.integrable_of_hasCompactSupport mu_supp

theorem rho_integrable : Integrable rho := rho_cont.integrable_of_hasCompactSupport rho_supp

theorem rho_int : ∫ t, rho t = 1 := by
  rw [rho_eq_conv, integral_convolution _ mu_integrable mu_integrable, mu_int]
  simp

theorem exists_rho_bound : ∃ C : ℝ, 1 ≤ C ∧ (∀ x, |rho x| ≤ C) ∧ (∀ x, |deriv rho x| ≤ C) := by
  obtain ⟨C1, h1⟩ := rho_supp.exists_bound_of_continuous rho_cont
  obtain ⟨C2, h2⟩ := rho_supp.deriv.exists_bound_of_continuous
    ((rho_smooth (n := 1)).continuous_deriv (by norm_num))
  exact ⟨max 1 (max C1 C2), le_max_left _ _, fun x => (h1 x).trans (by simp),
    fun x => (h2 x).trans (by simp)⟩

/-! ### `lag` -/

theorem lag_hasDerivAt (t : ℝ) : HasDerivAt lag (2 * rho t) t := by
  refine HasDerivAt.const_mul 2 ?_
  exact intervalIntegral.integral_hasDerivAt_right (rho_cont.intervalIntegrable _ _)
    rho_cont.aestronglyMeasurable.stronglyMeasurableAtFilter rho_cont.continuousAt

theorem lag_smooth {n : ℕ∞} : ContDiff ℝ n lag := by
  have : ContDiff ℝ ∞ lag := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (lag_hasDerivAt t).differentiableAt, ?_⟩
    have : deriv lag = fun t => 2 * rho t := funext fun t => (lag_hasDerivAt t).deriv
    rw [this]
    exact contDiff_const.mul rho_smooth
  exact this.of_le (by exact_mod_cast le_top)

@[fun_prop] theorem lag_cont : Continuous lag := (lag_smooth (n := 0)).continuous

theorem lag_zero : lag 0 = 0 := by simp [lag]

theorem lag_odd (t : ℝ) : lag (-t) = -lag t := by
  unfold lag
  have h : ∫ x in (0 : ℝ)..t, rho (-x) = ∫ x in (-t)..(-0), rho x :=
    intervalIntegral.integral_comp_neg rho
  simp_rw [rho_even] at h
  rw [neg_zero] at h
  rw [h, intervalIntegral.integral_symm (-t) 0]
  ring

theorem lag_mono : Monotone lag :=
  monotone_of_deriv_nonneg (fun t => (lag_hasDerivAt t).differentiableAt) fun t => by
    rw [(lag_hasDerivAt t).deriv]; exact mul_nonneg two_pos.le (rho_nonneg t)

theorem lag_one {t : ℝ} (ht : 2 ≤ t) : lag t = 1 := by
  have h1 : ∫ x in (-(t + 1))..(t + 1), rho x = 1 := by
    refine (intervalIntegral.integral_eq_integral_of_support_subset fun x hx => ?_).trans rho_int
    by_contra h
    refine hx (rho_zero ?_)
    by_contra h'
    push Not at h'
    have := abs_lt.1 h'
    exact h ⟨by linarith [this.1], by linarith [this.2]⟩
  have hi : ∀ a b, IntervalIntegrable rho volume a b := fun a b => rho_cont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi 0 _)] at h1
  have h2 : 2 * ∫ x in (0 : ℝ)..(t + 1), rho x = 1 := by
    have h3 := lag_odd (t + 1)
    unfold lag at h3
    rw [intervalIntegral.integral_symm] at h1
    linarith
  have h4 : ∫ x in t..(t + 1), rho x = 0 := by
    refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le (by linarith)] at hx
    exact rho_zero (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1])
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t _), h4, add_zero] at h2
  exact h2

theorem lag_le_one (t : ℝ) : lag t ≤ 1 := by
  have := lag_mono (le_max_left t 2)
  rwa [lag_one (le_max_right t 2)] at this

theorem neg_one_le_lag (t : ℝ) : -1 ≤ lag t := by
  have := lag_le_one (-t); rw [lag_odd] at this; linarith

theorem abs_lag_le (t : ℝ) : |lag t| ≤ 1 := abs_le.2 ⟨neg_one_le_lag t, lag_le_one t⟩

theorem lag_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ lag t := by
  rw [← lag_zero]; exact lag_mono ht

/-! ### One-sided kernels -/

theorem Us_smooth (d σ : ℝ) {n : ℕ∞} : ContDiff ℝ n (Us d σ) :=
  contDiff_const.sub (lag_smooth.comp (contDiff_id.div_const d))

@[fun_prop] theorem Us_cont (d σ : ℝ) : Continuous (Us d σ) := (Us_smooth d σ (n := 0)).continuous

theorem Us_hasDerivAt (d σ t : ℝ) : HasDerivAt (Us d σ) (-(2 * rho (t / d) * d⁻¹)) t := by
  have h := (lag_hasDerivAt (t / d)).comp t ((hasDerivAt_id t).div_const d)
  have := (hasDerivAt_const t σ).sub h
  refine this.congr_deriv ?_
  ring

theorem Us_abs (d : ℝ) {σ : ℝ} (hσ : |σ| ≤ 1) (t : ℝ) : |Us d σ t| ≤ 2 := by
  have := abs_lag_le (t / d)
  unfold Us
  rw [abs_le] at *
  constructor <;> linarith

theorem Us_neg (d σ t : ℝ) : Us d (-σ) (-t) = -Us d σ t := by
  unfold Us; rw [neg_div, lag_odd]; ring

/-! ### The kernel `U` -/

theorem U_pos (d : ℝ) {t : ℝ} (ht : 0 < t) : U d t = Us d 1 t := by rw [U, Real.sign_of_pos ht]
theorem U_neg (d : ℝ) {t : ℝ} (ht : t < 0) : U d t = Us d (-1) t := by rw [U, Real.sign_of_neg ht]
theorem U_zero' (d : ℝ) : U d 0 = 0 := by simp [U, Us, lag_zero]

theorem U_odd (d t : ℝ) : U d (-t) = -U d t := by
  rw [U, Real.sign_neg, Us_neg, U]

theorem U_abs {d : ℝ} (hd : 0 < d) (t : ℝ) : |U d t| ≤ 1 := by
  have key : ∀ t, 0 < t → |U d t| ≤ 1 := by
    intro t ht
    rw [U_pos d ht, Us]
    have h1 := lag_nonneg (div_pos ht hd).le
    have h2 := lag_le_one (t / d)
    rw [abs_le]; constructor <;> linarith
  rcases lt_trichotomy t 0 with h | h | h
  · have := key (-t) (by linarith)
    rwa [U_odd, abs_neg] at this
  · rw [h, U_zero']; norm_num
  · exact key t h

theorem U_supp {d : ℝ} (hd : 0 < d) {t : ℝ} (ht : 2 * d ≤ |t|) : U d t = 0 := by
  have key : ∀ t, 2 * d ≤ t → U d t = 0 := by
    intro t ht
    rw [U_pos d (by linarith), Us, lag_one, sub_self]
    rwa [le_div_iff₀ hd]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht; exact key t ht
  · rw [abs_of_nonpos h] at ht
    have := key (-t) ht
    rw [U_odd] at this; linarith

theorem sign_meas : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem U_meas (d : ℝ) : Measurable (U d) := by
  have : U d = fun t => Real.sign t - lag (t / d) := rfl
  rw [this]
  exact sign_meas.sub (lag_cont.measurable.comp (measurable_id.div_const d))

/-- Integration by parts against the lag kernel: `U' = 2 (δ_0 - ρ_d)`. -/
theorem U_ibp {d : ℝ} (hd : 0 < d) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hg' : HasCompactSupport g)
    (w : ℝ) : ∫ u, U d (w - u) * deriv g u =
      2 * g w - 2 * ∫ u, d⁻¹ * rho ((w - u) / d) * g u := by
  have hcd : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hi : Integrable (deriv g) := hcd.integrable_of_hasCompactSupport hg'.deriv
  have e1 : ∫ u, Real.sign (w - u) * deriv g u = 2 * g w := by
    have hs : Integrable fun u => Real.sign (w - u) * deriv g u := by
      refine hi.bdd_mul (c := 1) (sign_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun u => ?_
      rcases Real.sign_apply_eq (w - u) with h | h | h <;> simp [h]
    rw [← integral_add_compl measurableSet_Iic hs (s := Iic w), compl_Iic]
    have a1 : ∫ u in Iic w, Real.sign (w - u) * deriv g u = g w := by
      rw [← hg'.integral_Iic_deriv_eq hg w, integral_Iic_eq_integral_Iio,
        integral_Iic_eq_integral_Iio]
      refine setIntegral_congr_fun measurableSet_Iio fun u hu => ?_
      show Real.sign (w - u) * deriv g u = deriv g u
      rw [Real.sign_of_pos (sub_pos.2 hu), one_mul]
    have a2 : ∫ u in Ioi w, Real.sign (w - u) * deriv g u = g w := by
      have : ∫ u in Ioi w, Real.sign (w - u) * deriv g u = ∫ u in Ioi w, -deriv g u := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        show Real.sign (w - u) * deriv g u = -deriv g u
        rw [Real.sign_of_neg (sub_neg.2 hu), neg_one_mul]
      rw [this, integral_neg, hg'.integral_Ioi_deriv_eq hg w, neg_neg]
    rw [a1, a2]; ring
  have hL : Continuous fun u => lag ((w - u) / d) := by fun_prop
  have hR : Continuous fun u => -(2 * (d⁻¹ * rho ((w - u) / d))) := by fun_prop
  have e2 : ∫ u, lag ((w - u) / d) * deriv g u = 2 * ∫ u, d⁻¹ * rho ((w - u) / d) * g u := by
    rw [integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun u => lag ((w - u) / d)) (u' := fun u => -(2 * (d⁻¹ * rho ((w - u) / d))))
      (v := g) (v' := deriv g)]
    · rw [← integral_neg, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      show -(-(2 * (d⁻¹ * rho ((w - u) / d))) * g u) = 2 * (d⁻¹ * rho ((w - u) / d) * g u)
      ring
    · intro u _
      have h1 : HasDerivAt (fun u => (w - u) / d) (-1 / d) u :=
        ((hasDerivAt_id u).const_sub w).div_const d
      refine ((lag_hasDerivAt _).comp u h1).congr_deriv ?_
      field_simp
    · exact fun u _ => ((hg.differentiable one_ne_zero) u).hasDerivAt
    · exact (hL.mul hcd).integrable_of_hasCompactSupport hg'.deriv.mul_left
    · exact (hR.mul hg.continuous).integrable_of_hasCompactSupport hg'.mul_left
    · exact (hL.mul hg.continuous).integrable_of_hasCompactSupport hg'.mul_left
  have e3 : ∀ u, U d (w - u) * deriv g u =
      Real.sign (w - u) * deriv g u - lag ((w - u) / d) * deriv g u := by
    intro u; unfold U Us; ring
  simp_rw [e3]
  rw [integral_sub, e1, e2]
  · refine hi.bdd_mul (c := 1) (sign_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun u => ?_
    rcases Real.sign_apply_eq (w - u) with h | h | h <;> simp [h]
  · exact (hL.mul hcd).integrable_of_hasCompactSupport hg'.deriv.mul_left

/-- `ρ_d(w - u) = ∫ μ_d(x - u) μ_d(x - w) dx`. -/
theorem rho_scale {d : ℝ} (hd : 0 < d) (u w : ℝ) :
    d⁻¹ * rho ((w - u) / d) = ∫ x, mo d (x - u) * mo d (x - w) := by
  have h1 : ∫ x, mo d (x - u) * mo d (x - w) = ∫ x, mo d x * mo d (x + u - w) := by
    rw [← integral_add_right_eq_self (fun x => mo d (x - u) * mo d (x - w)) u]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show mo d (x + u - u) * _ = _
    rw [add_sub_cancel_right]
  rw [h1]
  have h2 : (fun x => mo d x * mo d (x + u - w)) =
      fun x => d⁻¹ * d⁻¹ * (fun y => mu y * mu ((w - u) / d - y)) (d⁻¹ * x) := by
    ext x
    show d⁻¹ * mu (x / d) * (d⁻¹ * mu ((x + u - w) / d)) = _
    rw [← mu_even ((x + u - w) / d), div_eq_inv_mul x d]
    have : -((x + u - w) / d) = (w - u) / d - d⁻¹ * x := by ring
    rw [this]; ring
  rw [h2, integral_const_mul,
    Measure.integral_comp_inv_mul_left (fun y => mu y * mu ((w - u) / d - y)) d, abs_of_pos hd]
  simp only [smul_eq_mul, rho]
  field_simp

end Bost.An.Cn
