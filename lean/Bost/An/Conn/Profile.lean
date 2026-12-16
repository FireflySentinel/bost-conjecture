import Bost.An.Conn.Defs

/-!
# The one-dimensional profiles

The window `ψ`, the mollifier `μ_d`, the lag kernel `U_d` and the distribution functions `cdf δ j`.
-/

open scoped BigOperators ContDiff Convolution
open MeasureTheory Set

noncomputable section

namespace Bost.An.Cn

/-! ### The window -/

theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := psiB.nonneg
theorem psi_le_one (x : ℝ) : psi x ≤ 1 := psiB.le_one
theorem abs_psi_le (x : ℝ) : |psi x| ≤ 1 := by
  rw [abs_of_nonneg (psi_nonneg x)]; exact psi_le_one x

theorem psi_smooth {n : ℕ∞} : ContDiff ℝ n psi := psiB.contDiff
@[fun_prop] theorem psi_cont : Continuous psi := psiB.continuous
theorem psi_diff : Differentiable ℝ psi := (psi_smooth (n := 1)).differentiable (by norm_num)

theorem psi_zero {x : ℝ} (hx : x ∉ Ioo (-(3 / 4) : ℝ) (-(1 / 4))) : psi x = 0 := by
  refine psiB.zero_of_le_dist ?_
  show (1 / 4 : ℝ) ≤ _
  rw [Real.dist_eq]
  by_contra h
  push Not at h
  rw [abs_lt] at h
  exact hx ⟨by linarith [h.1], by linarith [h.2]⟩

theorem psi_one {x : ℝ} (h1 : -(5 / 8) ≤ x) (h2 : x ≤ -(3 / 8)) : psi x = 1 := by
  refine psiB.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq]
  show _ ≤ (1 / 8 : ℝ)
  rw [abs_le]
  constructor <;> linarith

theorem psi_supp : HasCompactSupport psi := psiB.hasCompactSupport

theorem deriv_psi_supp : HasCompactSupport (deriv psi) := psi_supp.deriv

theorem deriv_psi_zero {x : ℝ} (hx : x ∉ Ioo (-(3 / 4) : ℝ) (-(1 / 4))) : deriv psi x = 0 := by
  have hm : IsMinOn psi univ x := by
    intro y _
    rw [Set.mem_ofPred_eq, psi_zero hx]
    exact psi_nonneg y
  exact (hm.isLocalMin Filter.univ_mem).deriv_eq_zero

theorem deriv_psi_cont : Continuous (deriv psi) :=
  (psi_smooth (n := 1)).continuous_deriv (by norm_num)

/-- A common bound for `ψ'`, `ψ''` and `(ψ²)''`. -/
theorem exists_psi_bound : ∃ C : ℝ, 1 ≤ C ∧ (∀ x, |deriv psi x| ≤ C) ∧
    (∀ x, |deriv (deriv psi) x| ≤ C) ∧ (∀ x, |deriv (deriv fun x => psi x ^ 2) x| ≤ C) := by
  have hs : ContDiff ℝ 2 fun x => psi x ^ 2 := (psi_smooth (n := 2)).pow 2
  have hs' : HasCompactSupport fun x => psi x ^ 2 := by
    have := psi_supp.mul_right (f' := psi)
    convert this using 1
    ext x; simp [sq]
  have h1 := deriv_psi_supp.exists_bound_of_continuous deriv_psi_cont
  have h2 := deriv_psi_supp.deriv.exists_bound_of_continuous
    (((contDiff_succ_iff_deriv (n := 1)).1 (psi_smooth (n := 2))).2.2.continuous_deriv (by norm_num))
  have h3 := hs'.deriv.deriv.exists_bound_of_continuous
    (((contDiff_succ_iff_deriv (n := 1)).1 hs).2.2.continuous_deriv (by norm_num))
  obtain ⟨C1, h1⟩ := h1
  obtain ⟨C2, h2⟩ := h2
  obtain ⟨C3, h3⟩ := h3
  refine ⟨max 1 (max C1 (max C2 C3)), le_max_left _ _, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact (h1 x).trans (by simp)
  · exact (h2 x).trans (by simp)
  · exact (h3 x).trans (by simp)

/-! ### The mollifier -/

theorem mu_nonneg (x : ℝ) : 0 ≤ mu x := muB.nonneg_normed x
theorem mu_smooth {n : ℕ∞} : ContDiff ℝ n mu := muB.contDiff_normed
@[fun_prop] theorem mu_cont : Continuous mu := muB.continuous_normed
theorem mu_even (x : ℝ) : mu (-x) = mu x := muB.normed_neg x
theorem mu_supp : HasCompactSupport mu := muB.hasCompactSupport_normed
theorem mu_int : ∫ x, mu x = 1 := muB.integral_normed
theorem mu_zero {x : ℝ} (hx : 1 ≤ |x|) : mu x = 0 := by
  by_contra h
  have : x ∈ Function.support (muB.normed volume) := h
  rw [muB.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at this
  exact absurd this (not_lt.2 hx)

theorem mo_eq (d : ℝ) : mo d = fun t => d⁻¹ * mu (d⁻¹ * t) := by
  ext t; rw [mo, div_eq_inv_mul]

theorem mo_nonneg {d : ℝ} (hd : 0 < d) (x : ℝ) : 0 ≤ mo d x :=
  mul_nonneg (inv_nonneg.2 hd.le) (mu_nonneg _)

theorem mo_smooth (d : ℝ) {n : ℕ∞} : ContDiff ℝ n (mo d) := by
  rw [mo_eq]
  exact contDiff_const.mul (mu_smooth.comp (contDiff_const.mul contDiff_id))

theorem mo_cont (d : ℝ) : Continuous (mo d) := (mo_smooth d (n := 0)).continuous

theorem mo_even (d x : ℝ) : mo d (-x) = mo d x := by rw [mo, mo, neg_div, mu_even]

theorem mo_zero {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : d ≤ |x|) : mo d x = 0 := by
  rw [mo, mu_zero, mul_zero]
  rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]
  exact hx

theorem mo_supp {d : ℝ} (hd : 0 < d) : HasCompactSupport (mo d) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -d) (b := d)) fun x hx => mo_zero hd ?_
  by_contra h
  push Not at h
  exact hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩

theorem mo_integrable {d : ℝ} (hd : 0 < d) : Integrable (mo d) :=
  (mo_cont d).integrable_of_hasCompactSupport (mo_supp hd)

theorem mo_int {d : ℝ} (hd : 0 < d) : ∫ x, mo d x = 1 := by
  rw [mo_eq]
  rw [integral_const_mul, Measure.integral_comp_inv_mul_left mu d, mu_int, abs_of_pos hd]
  simp [hd.ne']

/-- `∫ |μ^{(k)}|`. -/
def Cmu (k : ℕ) : ℝ := ∫ x, |iteratedDeriv k mu x|

theorem Cmu_nonneg (k : ℕ) : 0 ≤ Cmu k := integral_nonneg fun _ => abs_nonneg _

theorem mo_iter {d : ℝ} (k : ℕ) (x : ℝ) :
    iteratedDeriv k (mo d) x = d⁻¹ * ((d⁻¹) ^ k * iteratedDeriv k mu (d⁻¹ * x)) := by
  rw [mo_eq, iteratedDeriv_const_mul_field]
  congr 1
  rw [iteratedDeriv_comp_const_mul (mu_smooth (n := k))]

theorem mo_iter_int {d : ℝ} (hd : 0 < d) (k : ℕ) :
    ∫ x, |iteratedDeriv k (mo d) x| = (d⁻¹) ^ k * Cmu k := by
  simp_rw [mo_iter, abs_mul]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_inv_mul_left (fun x => |iteratedDeriv k mu x|) d, abs_of_pos hd,
    abs_of_pos (inv_pos.2 hd), abs_of_pos (pow_pos (inv_pos.2 hd) k), Cmu]
  simp only [smul_eq_mul]
  field_simp

/-! ### Averages of distribution functions -/

/-- `μ_d * G`. -/
def cv (d : ℝ) (G : ℝ → ℝ) (t : ℝ) : ℝ := ∫ w, mo d w * G (t - w)

theorem cdf_zero (δ : ℕ → ℝ) : cdf δ 0 = cv (δ 0) heav := rfl
theorem cdf_succ (δ : ℕ → ℝ) (j : ℕ) : cdf δ (j + 1) = cv (δ (j + 1)) (cdf δ j) := rfl

theorem cv_eq_conv (d : ℝ) (G : ℝ → ℝ) :
    cv d G = (mo d) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G := by
  ext t; rw [convolution_def]; rfl

theorem cv_eq (d : ℝ) (G : ℝ → ℝ) (t : ℝ) : cv d G t = ∫ w, mo d (t - w) * G w := by
  have := integral_sub_left_eq_self (fun w => mo d w * G (t - w)) volume t
  rw [cv, ← this]
  simp

/-- A distribution function up to the precision `a`. -/
structure Dist (G : ℝ → ℝ) (a : ℝ) : Prop where
  mono : Monotone G
  zero : ∀ t, t ≤ -a → G t = 0
  one : ∀ t, a < t → G t = 1

namespace Dist
variable {G : ℝ → ℝ} {a : ℝ}

theorem nonneg (h : Dist G a) (t : ℝ) : 0 ≤ G t := by
  rcases le_total t (-a) with ht | ht
  · rw [h.zero t ht]
  · rw [← h.zero (-a) le_rfl]; exact h.mono ht

theorem le_one (h : Dist G a) (t : ℝ) : G t ≤ 1 := by
  have := h.one (max t a + 1) (by linarith [le_max_right t a])
  rw [← this]
  exact h.mono (by linarith [le_max_left t a])

theorem abs_le (h : Dist G a) (t : ℝ) : |G t| ≤ 1 := by
  rw [abs_of_nonneg (h.nonneg t)]; exact h.le_one t

theorem meas (h : Dist G a) : Measurable G := h.mono.measurable

theorem locInt (h : Dist G a) : LocallyIntegrable G := h.mono.locallyIntegrable

theorem mul_int (h : Dist G a) {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable fun w => f w * G (t - w) := by
  refine hf.mul_bdd (c := 1) ?_ ?_
  · exact (h.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun w => h.abs_le _

theorem cv (h : Dist G a) {d : ℝ} (hd : 0 < d) : Dist (Cn.cv d G) (a + d) where
  mono s t hst := by
    refine integral_mono (h.mul_int (mo_integrable hd) s) (h.mul_int (mo_integrable hd) t) fun w => ?_
    exact mul_le_mul_of_nonneg_left (h.mono (by linarith)) (mo_nonneg hd w)
  zero t ht := by
    rw [Cn.cv]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w => ?_)
    show mo d w * G (t - w) = 0
    rcases le_or_gt d |w| with hw | hw
    · rw [mo_zero hd hw, zero_mul]
    · rw [h.zero _ (by linarith [(abs_lt.1 hw).1]), mul_zero]
  one t ht := by
    rw [Cn.cv, ← mo_int hd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    show mo d w * G (t - w) = mo d w
    rcases le_or_gt d |w| with hw | hw
    · rw [mo_zero hd hw, zero_mul]
    · rw [h.one _ (by linarith [(abs_lt.1 hw).2]), mul_one]

theorem weaken (h : Dist G a) {a' : ℝ} (ha : a ≤ a') : Dist G a' :=
  ⟨h.mono, fun t ht => h.zero t (by linarith), fun t ht => h.one t (by linarith)⟩

end Dist

theorem heav_dist : Dist heav 0 where
  mono s t hst := by
    unfold heav
    split_ifs with h1 h2 <;> norm_num
    exact h2 (h1.trans_le hst)
  zero t ht := by simp only [neg_zero] at ht; simp [heav, not_lt.2 ht]
  one t ht := by simp [heav, ht]

theorem conv_smooth {f G : ℝ → ℝ} (hf : HasCompactSupport f) (hf' : ContDiff ℝ ∞ f)
    (hG : LocallyIntegrable G) : ContDiff ℝ ∞ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) :=
  hf.contDiff_convolution_left _ hf' hG

theorem conv_iter {G : ℝ → ℝ} (hG : LocallyIntegrable G) (k : ℕ) :
    ∀ {f : ℝ → ℝ}, HasCompactSupport f → ContDiff ℝ ∞ f →
    iteratedDeriv k (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) =
      (iteratedDeriv k f) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G := by
  induction k with
  | zero => intro f _ _; simp
  | succ k ih =>
    intro f hf hf'
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have : deriv (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) =
        (deriv f) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G := by
      ext x
      exact (hf.hasDerivAt_convolution_left _ (hf'.of_le (by exact_mod_cast le_top)) hG x).deriv
    rw [this]
    exact ih hf.deriv ((contDiff_infty_iff_deriv (f := f)).1 hf').2

theorem cv_smooth {d : ℝ} (hd : 0 < d) {G : ℝ → ℝ} (hG : LocallyIntegrable G) :
    ContDiff ℝ ∞ (cv d G) := by
  rw [cv_eq_conv]; exact conv_smooth (mo_supp hd) (mo_smooth d) hG

theorem cv_iter {d : ℝ} (hd : 0 < d) {G : ℝ → ℝ} (hG : LocallyIntegrable G) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (cv d G) t = ∫ w, iteratedDeriv k (mo d) w * G (t - w) := by
  rw [cv_eq_conv, conv_iter hG k (mo_supp hd) (mo_smooth d), convolution_def]
  rfl

theorem mo_iter_supp {d : ℝ} (hd : 0 < d) (k : ℕ) : HasCompactSupport (iteratedDeriv k (mo d)) := by
  induction k with
  | zero => simpa using mo_supp hd
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem mo_iter_cont (d : ℝ) (k : ℕ) : Continuous (iteratedDeriv k (mo d)) :=
  (mo_smooth d (n := ⊤)).continuous_iteratedDeriv k (by exact_mod_cast le_top)

theorem mo_iter_integrable {d : ℝ} (hd : 0 < d) (k : ℕ) : Integrable (iteratedDeriv k (mo d)) :=
  (mo_iter_cont d k).integrable_of_hasCompactSupport (mo_iter_supp hd k)

theorem cv_iter_bound {d : ℝ} (hd : 0 < d) {G : ℝ → ℝ} {a : ℝ} (hG : Dist G a) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k (cv d G) t| ≤ (d⁻¹) ^ k * Cmu k := by
  rw [cv_iter hd hG.locInt, ← mo_iter_int hd]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono (hG.mul_int (mo_iter_integrable hd k) t).abs (mo_iter_integrable hd k).abs ?_
  intro w
  show |iteratedDeriv k (mo d) w * G (t - w)| ≤ |iteratedDeriv k (mo d) w|
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hG.abs_le _)

/-! ### The distribution functions `cdf δ j` -/

section cdf
variable {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j)
include h0

theorem cdf_dist' (j : ℕ) : Dist (cdf δ j) (∑ i ∈ Finset.range (j + 1), δ i) := by
  induction j with
  | zero =>
    rw [cdf_zero]
    simpa using heav_dist.cv (h0 0)
  | succ j ih =>
    rw [cdf_succ, Finset.sum_range_succ]
    exact ih.cv (h0 _)

theorem cdf_smooth (j : ℕ) : ContDiff ℝ ∞ (cdf δ j) := by
  cases j with
  | zero => exact cv_smooth (h0 0) heav_dist.locInt
  | succ j => exact cv_smooth (h0 _) (cdf_dist' h0 j).locInt

theorem cdf_iter_bound (j k : ℕ) (t : ℝ) : |iteratedDeriv k (cdf δ j) t| ≤ ((δ j)⁻¹) ^ k * Cmu k := by
  cases j with
  | zero => exact cv_iter_bound (h0 0) heav_dist k t
  | succ j => exact cv_iter_bound (h0 _) (cdf_dist' h0 j) k t

theorem cdf_dist (h2 : ∀ j, 2 * δ j ≤ δ (j + 1)) (j : ℕ) : Dist (cdf δ j) (2 * δ j) := by
  refine (cdf_dist' h0 j).weaken ?_
  induction j with
  | zero => simp; linarith [h0 0]
  | succ j ih => rw [Finset.sum_range_succ]; linarith [h2 j]

end cdf

end Bost.An.Cn
