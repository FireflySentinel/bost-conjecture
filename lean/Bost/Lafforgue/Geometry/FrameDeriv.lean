module

public import Bost.Lafforgue.Geometry.Space
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob
open NormedSpace Set Filter Topology Bost.Lafforgue.Geometry

namespace Bost.Lafforgue.Geometry

noncomputable def shcD (x : ℝ) : ℝ := (x * Real.cosh x - Real.sinh x) / x ^ 2

theorem hasDerivAt_shc {x : ℝ} (hx : x ≠ 0) : HasDerivAt shc (shcD x) x := by
  have h := (Real.hasDerivAt_sinh x).div (hasDerivAt_id x) hx
  have e : shc =ᶠ[𝓝 x] fun y => Real.sinh y / id y :=
    (eventually_ne_nhds hx).mono fun y hy => shc_of_ne hy
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  simp only [shcD, id]
  ring

theorem shc_eq_dslope : shc = dslope Real.sinh 0 := by
  funext x
  by_cases hx : x = 0
  · subst hx
    rw [shc_zero, dslope_same, Real.deriv_sinh, Real.cosh_zero]
  · rw [shc_of_ne hx, dslope_of_ne _ hx, slope_def_field, Real.sinh_zero, sub_zero, sub_zero]

theorem continuous_shc : Continuous shc := by
  rw [shc_eq_dslope, ← continuousOn_univ]
  exact (continuousOn_dslope Filter.univ_mem).mpr
    ⟨Real.continuous_sinh.continuousOn, Real.differentiable_sinh 0⟩

theorem shcD_neg (x : ℝ) : shcD (-x) = -shcD x := by
  simp only [shcD, Real.cosh_neg, Real.sinh_neg, neg_sq]
  ring

theorem abs_shcD_le_of_pos {x : ℝ} (hx : 0 < x) : |shcD x| ≤ shc x := by
  have hs : x ≤ Real.sinh x := Real.self_le_sinh_iff.mpr hx.le
  have he : Real.cosh x - Real.sinh x = Real.exp (-x) := Real.cosh_sub_sinh x
  have he' : Real.cosh x + Real.sinh x = Real.exp x := Real.cosh_add_sinh x
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : 1 - 2 * x ≤ Real.exp (-(2 * x)) := by linarith [Real.add_one_le_exp (-(2 * x))]
  have h6 : Real.exp (-x) = Real.exp x * Real.exp (-(2 * x)) := by
    rw [← Real.exp_add]
    ring_nf
  have h7 : Real.exp x - 2 * (x * Real.exp x) ≤ Real.exp (-x) := by
    calc Real.exp x - 2 * (x * Real.exp x) = Real.exp x * (1 - 2 * x) := by ring
      _ ≤ Real.exp x * Real.exp (-(2 * x)) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos x).le
      _ = Real.exp (-x) := h6.symm
  have hsinh : Real.sinh x = (Real.exp x - Real.exp (-x)) / 2 := Real.sinh_eq x
  have hxc : x * Real.cosh x + x * Real.sinh x = x * Real.exp x := by rw [← he']; ring
  have hm : x * Real.cosh x - x * Real.sinh x = x * Real.exp (-x) := by rw [← he]; ring
  have hle : x * Real.exp (-x) ≤ x := mul_le_of_le_one_right hx.le h1
  have hup : x * Real.cosh x - Real.sinh x ≤ x * Real.sinh x := by linarith
  have hlo : -(x * Real.sinh x) ≤ x * Real.cosh x - Real.sinh x := by linarith
  rw [shc_of_ne hx.ne', shcD, abs_div, abs_of_pos (pow_pos hx 2),
    div_le_div_iff₀ (pow_pos hx 2) hx]
  have := abs_le.mpr ⟨hlo, hup⟩
  calc |x * Real.cosh x - Real.sinh x| * x ≤ x * Real.sinh x * x :=
        mul_le_mul_of_nonneg_right this hx.le
    _ = Real.sinh x * x ^ 2 := by ring

theorem abs_shcD_le (x : ℝ) : |shcD x| ≤ shc x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have := abs_shcD_le_of_pos (neg_pos.mpr hx)
    rwa [shcD_neg, abs_neg, shc_neg] at this
  · subst hx
    simp [shcD, shc_zero]
  · exact abs_shcD_le_of_pos hx

theorem shc_sub_le_of_nonneg {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    shc q - shc p ≤ (q - p) * shc q := by
  rcases eq_or_lt_of_le hpq with h | h
  · subst h
    simp
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope shc shcD h continuous_shc.continuousOn
      (fun c hc => hasDerivAt_shc (ne_of_gt (lt_of_le_of_lt hp hc.1)))
    have hc0 : 0 < c := lt_of_le_of_lt hp hc.1
    have hcq : shcD c ≤ shc q := (le_abs_self _).trans ((abs_shcD_le c).trans
      (shc_le_shc (by rw [abs_of_pos hc0, abs_of_pos (hc0.trans hc.2)]; exact hc.2.le)))
    have hqp : 0 < q - p := sub_pos.mpr h
    rw [eq_div_iff hqp.ne'] at hc'
    rw [← hc', mul_comm]
    exact mul_le_mul_of_nonneg_left hcq hqp.le

theorem abs_shc_sub_le (a b : ℝ) : |shc b - shc a| ≤ |b - a| * shc (max |a| |b|) := by
  rw [← shc_abs a, ← shc_abs b]
  rcases le_total |a| |b| with h | h
  · have h1 := shc_sub_le_of_nonneg (abs_nonneg a) h
    have h0 : 0 ≤ shc |b| - shc |a| :=
      sub_nonneg.mpr (shc_le_shc (by rw [abs_abs, abs_abs]; exact h))
    rw [abs_of_nonneg h0, max_eq_right h]
    calc shc |b| - shc |a| ≤ (|b| - |a|) * shc |b| := h1
      _ ≤ |b - a| * shc |b| :=
        mul_le_mul_of_nonneg_right (abs_sub_abs_le_abs_sub b a) (shc_pos _).le
  · have h1 := shc_sub_le_of_nonneg (abs_nonneg b) h
    have h0 : shc |b| - shc |a| ≤ 0 :=
      sub_nonpos.mpr (shc_le_shc (by rw [abs_abs, abs_abs]; exact h))
    rw [abs_of_nonpos h0, neg_sub, max_eq_left h, abs_sub_comm]
    calc shc |a| - shc |b| ≤ (|a| - |b|) * shc |a| := h1
      _ ≤ |a - b| * shc |a| :=
        mul_le_mul_of_nonneg_right (abs_sub_abs_le_abs_sub a b) (shc_pos _).le

theorem sinh_le_mul_shc {Y : ℝ} (hY : 0 ≤ Y) : Real.sinh Y ≤ Y * shc Y := by
  rcases eq_or_lt_of_le hY with h | h
  · subst h
    simp
  · rw [shc_of_ne h.ne', mul_div_cancel₀ _ h.ne']

theorem cosh_le_mul_shc {Y : ℝ} (hY : 0 ≤ Y) : Real.cosh Y ≤ (1 + Y) * shc Y := by
  rcases eq_or_lt_of_le hY with h | h
  · subst h
    simp [shc_zero]
  · have hs : Y ≤ Real.sinh Y := Real.self_le_sinh_iff.mpr hY
    have he : Real.cosh Y - Real.sinh Y = Real.exp (-Y) := Real.cosh_sub_sinh Y
    have h1 : Real.exp (-Y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hm : Y * Real.cosh Y - Y * Real.sinh Y = Y * Real.exp (-Y) := by rw [← he]; ring
    have hle : Y * Real.exp (-Y) ≤ Y := mul_le_of_le_one_right hY h1
    rw [shc_of_ne h.ne', ← mul_div_assoc, le_div_iff₀ h]
    nlinarith

theorem shc_add_one_le {Y : ℝ} (hY : 0 ≤ Y) : shc (Y + 1) ≤ 3 * shc Y := by
  have hY1 : 0 < Y + 1 := by linarith
  rw [shc_of_ne hY1.ne', div_le_iff₀ hY1, Real.sinh_add]
  have hs : Real.sinh Y ≤ (Y + 1) * shc Y :=
    (sinh_le_mul_shc hY).trans (mul_le_mul_of_nonneg_right (by linarith) (shc_pos Y).le)
  have hc : Real.cosh Y ≤ (Y + 1) * shc Y := by
    have := cosh_le_mul_shc hY
    rwa [add_comm 1 Y] at this
  have h1 : 0 ≤ Real.cosh 1 := (Real.cosh_pos 1).le
  have h2 : 0 ≤ Real.sinh 1 := Real.sinh_nonneg_iff.mpr zero_le_one
  have h3 : Real.cosh 1 + Real.sinh 1 ≤ 3 := by
    rw [Real.cosh_add_sinh]
    linarith [Real.exp_one_lt_three]
  have hp : 0 ≤ (Y + 1) * shc Y := mul_nonneg hY1.le (shc_pos Y).le
  calc Real.sinh Y * Real.cosh 1 + Real.cosh Y * Real.sinh 1 ≤
        (Y + 1) * shc Y * Real.cosh 1 + (Y + 1) * shc Y * Real.sinh 1 :=
        add_le_add (mul_le_mul_of_nonneg_right hs h1) (mul_le_mul_of_nonneg_right hc h2)
    _ = (Real.cosh 1 + Real.sinh 1) * ((Y + 1) * shc Y) := by ring
    _ ≤ 3 * ((Y + 1) * shc Y) := mul_le_mul_of_nonneg_right h3 hp
    _ = 3 * shc Y * (Y + 1) := by ring

theorem cosh_le_two_sinh {X : ℝ} (hX : 1 ≤ X) : Real.cosh X ≤ 2 * Real.sinh X := by
  have hE : 2 ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have hm : Real.exp X * Real.exp (-X) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-X)
  have : 3 * Real.exp (-X) ≤ Real.exp X := by nlinarith
  rw [Real.cosh_eq, Real.sinh_eq]
  linarith

theorem shc_add_le {X Y : ℝ} (hX : 1 ≤ X) (hY : 0 ≤ Y) :
    shc (X + Y) ≤ 3 * Real.sinh X * shc Y := by
  have hXY : 0 < X + Y := by linarith
  rw [shc_of_ne hXY.ne', div_le_iff₀ hXY, Real.sinh_add]
  have hsX : 0 ≤ Real.sinh X := Real.sinh_nonneg_iff.mpr (by linarith)
  have hsY : 0 ≤ Real.sinh Y := Real.sinh_nonneg_iff.mpr hY
  have hshc := (shc_pos Y).le
  have hc : Real.cosh Y ≤ (X + Y) * shc Y :=
    (cosh_le_mul_shc hY).trans (mul_le_mul_of_nonneg_right (by linarith) hshc)
  have hs : Real.sinh Y ≤ (X + Y) * shc Y :=
    (sinh_le_mul_shc hY).trans (mul_le_mul_of_nonneg_right (by linarith) hshc)
  calc Real.sinh X * Real.cosh Y + Real.cosh X * Real.sinh Y ≤
        Real.sinh X * ((X + Y) * shc Y) + 2 * Real.sinh X * ((X + Y) * shc Y) :=
        add_le_add (mul_le_mul_of_nonneg_left hc hsX)
          (mul_le_mul (cosh_le_two_sinh hX) hs hsY (by linarith))
    _ = 3 * Real.sinh X * shc Y * (X + Y) := by ring

theorem abs_shc_add_sub_le (x y : ℝ) : |shc (x + y) - shc y| ≤ 4 * |x| * (shc x * shc y) := by
  rcases le_or_gt |x| 1 with hx | hx
  · have h1 := abs_shc_sub_le y (x + y)
    rw [add_sub_cancel_right] at h1
    have h2 : shc (max |y| |x + y|) ≤ shc (|y| + 1) := by
      refine shc_le_shc ?_
      rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg y)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ |y| + 1)]
      exact max_le (by linarith) (by linarith [abs_add_le x y])
    have h3 := shc_add_one_le (abs_nonneg y)
    rw [shc_abs] at h3
    have h4 := one_le_shc x
    have h5 := mul_nonneg (mul_nonneg (abs_nonneg x) (shc_pos y).le) (sub_nonneg.mpr h4)
    calc |shc (x + y) - shc y| ≤ |x| * shc (max |y| |x + y|) := h1
      _ ≤ |x| * (3 * shc y) := mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg x)
      _ ≤ 4 * |x| * (shc x * shc y) := by nlinarith [shc_pos y, abs_nonneg x]
  · have hX : 0 < |x| := by linarith
    have hsx : |x| * shc x = Real.sinh |x| := by
      rw [← shc_abs x, shc_of_ne hX.ne', mul_div_cancel₀ _ hX.ne']
    have hsX1 : 1 ≤ Real.sinh |x| := le_trans hx.le (Real.self_le_sinh_iff.mpr (abs_nonneg x))
    have h1 : |shc (x + y) - shc y| ≤ shc (x + y) + shc y := by
      have p1 := shc_pos (x + y)
      have p2 := shc_pos y
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : shc (x + y) ≤ shc (|x| + |y|) := shc_le_shc (by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |x| + |y|)]
      exact abs_add_le x y)
    have h3 := shc_add_le hx.le (abs_nonneg y)
    rw [shc_abs] at h3
    have h4 : shc y ≤ Real.sinh |x| * shc y := le_mul_of_one_le_left (shc_pos y).le hsX1
    calc |shc (x + y) - shc y| ≤ shc (x + y) + shc y := h1
      _ ≤ 3 * Real.sinh |x| * shc y + Real.sinh |x| * shc y := add_le_add (h2.trans h3) h4
      _ = 4 * (|x| * shc x) * shc y := by rw [hsx]; ring
      _ = 4 * |x| * (shc x * shc y) := by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def frameDer (A u z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fderiv ℝ (fun B : Matrix ι ι ℝ => frameL B z) A u

theorem contDiff_frameL_left (z : Matrix ι ι ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun B : Matrix ι ι ℝ => frameL B z :=
  contDiff_frameL_apply contDiff_id contDiff_const

theorem hasFDerivAt_frameL_left (A z : Matrix ι ι ℝ) :
    HasFDerivAt (fun B : Matrix ι ι ℝ => frameL B z)
      (fderiv ℝ (fun B : Matrix ι ι ℝ => frameL B z) A) A :=
  ((contDiff_frameL_left z (n := 1)).differentiable one_ne_zero A).hasFDerivAt

theorem hasDerivAt_frameL_line (A u z : Matrix ι ι ℝ) :
    HasDerivAt (fun ε : ℝ => frameL (A + ε • u) z) (frameDer A u z) 0 :=
  (hasFDerivAt_frameL_left A z).comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line A u)
    (by simp only [zero_smul, add_zero])

theorem frameL_conj {R : Matrix ι ι ℝ} (h1 : Rᵀ * R = 1) (h2 : R * Rᵀ = 1)
    (Y W : Matrix ι ι ℝ) : frameL (R * Y * Rᵀ) (R * W * Rᵀ) = R * frameL Y W * Rᵀ := by
  rw [frameL_apply, frameL_apply, show -(R * Y * Rᵀ) = R * (-Y) * Rᵀ by
      rw [Matrix.mul_neg, Matrix.neg_mul],
    show (2 : ℝ) • (R * Y * Rᵀ) = R * ((2 : ℝ) • Y) * Rᵀ by rw [Matrix.mul_smul, Matrix.smul_mul],
    exp_conj_orth h1 h2, dexp_conj h2 h1, conj_mul_conj h1]

theorem frameDer_conj {R : Matrix ι ι ℝ} (h1 : Rᵀ * R = 1) (h2 : R * Rᵀ = 1)
    (A u z : Matrix ι ι ℝ) :
    frameDer (R * A * Rᵀ) (R * u * Rᵀ) (R * z * Rᵀ) = R * frameDer A u z * Rᵀ := by
  have e : (fun ε : ℝ => frameL (R * A * Rᵀ + ε • (R * u * Rᵀ)) (R * z * Rᵀ)) =
      fun ε => R * frameL (A + ε • u) z * Rᵀ := by
    funext ε
    rw [show R * A * Rᵀ + ε • (R * u * Rᵀ) = R * (A + ε • u) * Rᵀ by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul], frameL_conj h1 h2]
  have h := hasDerivAt_frameL_line (R * A * Rᵀ) (R * u * Rᵀ) (R * z * Rᵀ)
  rw [e] at h
  exact h.unique (((hasDerivAt_frameL_line A u z).const_mul R).mul_const Rᵀ)

theorem hasDerivAt_exp_smul_line (K : Matrix ι ι ℝ) :
    HasDerivAt (fun ε : ℝ => exp (ε • K)) K 0 := by
  have h := hasDerivAt_exp_line 0 K
  simp only [zero_add, dexp_zero] at h
  exact h

theorem frameDer_comm {K : Matrix ι ι ℝ} (hK : Kᵀ = -K) (D z : Matrix ι ι ℝ) :
    frameDer D (K * D - D * K) z =
      K * frameL D z - frameL D z * K - frameL D (K * z - z * K) := by
  have hT : ∀ ε : ℝ, (exp (ε • K))ᵀ = exp (ε • (-K)) := fun ε => by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, hK]
  have h1 : ∀ ε : ℝ, (exp (ε • K))ᵀ * exp (ε • K) = 1 := fun ε => by
    rw [hT, smul_neg, exp_neg_mul_exp]
  have h2 : ∀ ε : ℝ, exp (ε • K) * (exp (ε • K))ᵀ = 1 := fun ε => by
    rw [hT, smul_neg, exp_mul_exp_neg]
  have e : (fun ε : ℝ => frameL (exp (ε • K) * D * exp (ε • (-K))) z) =
      fun ε => exp (ε • K) * frameL D (exp (ε • (-K)) * z * exp (ε • K)) * exp (ε • (-K)) := by
    funext ε
    have h := frameL_conj (h1 ε) (h2 ε) D ((exp (ε • K))ᵀ * z * exp (ε • K))
    rw [conj_conj (h2 ε), hT] at h
    exact h
  have hR := hasDerivAt_exp_smul_line K
  have hRm := hasDerivAt_exp_smul_line (-K)
  have hY : HasDerivAt (fun ε : ℝ => exp (ε • K) * D * exp (ε • (-K))) (K * D - D * K) 0 := by
    refine ((hR.mul_const D).mul hRm).congr_deriv ?_
    simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul, mul_neg]
    abel
  have hL := (hasFDerivAt_frameL_left D z).comp_hasDerivAt_of_eq (0 : ℝ) hY
    (by simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul])
  have hL' : HasDerivAt
      (fun ε : ℝ => exp (ε • K) * frameL D (exp (ε • (-K)) * z * exp (ε • K)) * exp (ε • (-K)))
      (frameDer D (K * D - D * K) z) 0 := by
    rw [← e]
    exact hL
  have hW : HasDerivAt (fun ε : ℝ => exp (ε • (-K)) * z * exp (ε • K)) (-(K * z - z * K)) 0 := by
    refine ((hRm.mul_const z).mul hR).congr_deriv ?_
    simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul, neg_mul]
    abel
  have hFW : HasDerivAt (fun ε : ℝ => frameL D (exp (ε • (-K)) * z * exp (ε • K)))
      (-frameL D (K * z - z * K)) 0 :=
    ((frameL D).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hW).congr_deriv
      (map_neg (frameL D) (K * z - z * K))
  have hRHS := (hR.mul hFW).mul hRm
  refine hL'.unique (hRHS.congr_deriv ?_)
  simp only [Pi.mul_apply, zero_smul, NormedSpace.exp_zero, mul_one, one_mul, mul_neg]
  abel

theorem frameL_diag_apply (a : ι → ℝ) (W : Matrix ι ι ℝ) (k l : ι) :
    frameL (Matrix.diagonal a) W k l = shc (a k - a l) * W k l := by
  have h1 : (1 : Matrix ι ι ℝ)ᵀ * 1 = 1 := by rw [Matrix.transpose_one, Matrix.one_mul]
  have h2 : (1 : Matrix ι ι ℝ) * 1ᵀ = 1 := by rw [Matrix.transpose_one, Matrix.one_mul]
  have h := frameL_spectral h1 h2 a W
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h
  rw [h, Matrix.of_apply]

theorem matrix_eq_sum_smul (M : Matrix ι ι ℝ) :
    M = ∑ k, ∑ l, M k l • (Matrix.single k l (1 : ℝ) : Matrix ι ι ℝ) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [Matrix.smul_single, smul_eq_mul, mul_one]

theorem hasDerivAt_matrix_of {f : ℝ → ι → ι → ℝ} {f' : ι → ι → ℝ} {x : ℝ}
    (h : ∀ k l, HasDerivAt (fun ε => f ε k l) (f' k l) x) :
    HasDerivAt (fun ε => Matrix.of (f ε)) (Matrix.of f') x := by
  have e : (fun ε => Matrix.of (f ε)) =
      fun ε => ∑ k, ∑ l, f ε k l • (Matrix.single k l (1 : ℝ) : Matrix ι ι ℝ) := by
    funext ε
    exact matrix_eq_sum_smul (Matrix.of (f ε))
  rw [e, matrix_eq_sum_smul (Matrix.of f')]
  refine (HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
    (h k l).smul_const (Matrix.single k l (1 : ℝ) : Matrix ι ι ℝ)).congr_deriv ?_
  simp only [Matrix.of_apply]

omit [Fintype ι] in
theorem diagonal_add_smul (a d : ι → ℝ) (ε : ℝ) :
    Matrix.diagonal a + ε • Matrix.diagonal d = Matrix.diagonal fun k => a k + ε * d k := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ h]

theorem frameDer_diag {a : ι → ℝ} (ha : Function.Injective a) (d : ι → ℝ) (z : Matrix ι ι ℝ) :
    frameDer (Matrix.diagonal a) (Matrix.diagonal d) z =
      Matrix.of fun k l => shcD (a k - a l) * (d k - d l) * z k l := by
  have e : (fun ε : ℝ => frameL (Matrix.diagonal a + ε • Matrix.diagonal d) z) =
      fun ε => Matrix.of fun k l => shc ((a k + ε * d k) - (a l + ε * d l)) * z k l := by
    funext ε
    ext k l
    rw [diagonal_add_smul, frameL_diag_apply, Matrix.of_apply]
  have h := hasDerivAt_frameL_line (Matrix.diagonal a) (Matrix.diagonal d) z
  rw [e] at h
  refine h.unique (hasDerivAt_matrix_of fun k l => ?_)
  by_cases hkl : k = l
  · subst hkl
    simp only [sub_self, mul_zero, zero_mul]
    exact hasDerivAt_const _ _
  · have hne : a k - a l ≠ 0 := sub_ne_zero.mpr (ha.ne hkl)
    have hg : HasDerivAt (fun ε : ℝ => (a k + ε * d k) - (a l + ε * d l)) (d k - d l) 0 :=
      ((hasDerivAt_mul_const (d k)).const_add (a k)).sub
        ((hasDerivAt_mul_const (d l)).const_add (a l))
    have hs : HasDerivAt shc (shcD (a k - a l)) ((a k + 0 * d k) - (a l + 0 * d l)) := by
      rw [zero_mul, zero_mul, add_zero, add_zero]
      exact hasDerivAt_shc hne
    exact (hs.comp (0 : ℝ) hg).mul_const (z k l)

theorem norm_frameDer_diag_inj {a : ι → ℝ} (ha : Function.Injective a) {u z : Matrix ι ι ℝ}
    (hu : uᵀ = u) :
    ‖frameDer (Matrix.diagonal a) u z‖ ≤
      8 * ‖frameL (Matrix.diagonal a) u‖ * ‖frameL (Matrix.diagonal a) z‖ := by
  set K : Matrix ι ι ℝ := Matrix.of fun k m => if k = m then 0 else u k m / (a m - a k)
    with hKdef
  have hu' : ∀ k m, u m k = u k m := fun k m => by
    rw [← Matrix.transpose_apply u k m, hu]
  have hKkk : ∀ k, K k k = 0 := fun k => by rw [hKdef, Matrix.of_apply, ite_eq_left rfl]
  have hKkm : ∀ k m, k ≠ m → K k m = u k m / (a m - a k) := fun k m h => by
    rw [hKdef, Matrix.of_apply, ite_eq_right h]
  have hK : Kᵀ = -K := by
    ext k m
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    by_cases h : k = m
    · subst h
      rw [hKkk, neg_zero]
    · rw [hKkm m k (Ne.symm h), hKkm k m h, hu' k m, ← neg_sub (a m) (a k), div_neg]
  have hdec : u = (K * Matrix.diagonal a - Matrix.diagonal a * K) +
      Matrix.diagonal (fun k => u k k) := by
    ext k m
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : k = m
    · subst h
      rw [hKkk, Matrix.diagonal_apply_eq]
      ring
    · have hne : a m - a k ≠ 0 := sub_ne_zero.mpr (ha.ne (Ne.symm h))
      rw [hKkm k m h, Matrix.diagonal_apply_ne _ h, add_zero,
        show u k m / (a m - a k) * a m - a k * (u k m / (a m - a k)) =
          u k m / (a m - a k) * (a m - a k) by ring, div_mul_cancel₀ _ hne]
  have hform : frameDer (Matrix.diagonal a) u z =
      K * frameL (Matrix.diagonal a) z - frameL (Matrix.diagonal a) z * K -
        frameL (Matrix.diagonal a) (K * z - z * K) +
        Matrix.of fun k l => shcD (a k - a l) * (u k k - u l l) * z k l := by
    rw [← frameDer_comm hK, ← frameDer_diag ha (fun k => u k k) z]
    conv_lhs => rw [hdec]
    simp only [frameDer, map_add]
  set U : Matrix ι ι ℝ := Matrix.of fun k m => |u k m| * shc (a k - a m) with hU
  set Z : Matrix ι ι ℝ := Matrix.of fun k m => |z k m| * shc (a k - a m) with hZ
  have hUnn : ∀ k m, 0 ≤ U k m := fun k m => by
    rw [hU, Matrix.of_apply]
    exact mul_nonneg (abs_nonneg _) (shc_pos _).le
  have hZnn : ∀ k m, 0 ≤ Z k m := fun k m => by
    rw [hZ, Matrix.of_apply]
    exact mul_nonneg (abs_nonneg _) (shc_pos _).le
  have hentry : ∀ k l, |frameDer (Matrix.diagonal a) u z k l| ≤
      4 * ((U * Z) k l + (Z * U) k l) := by
    intro k l
    set s := shc (a k - a l)
    set c := shcD (a k - a l)
    have hc : |c| ≤ s := abs_shcD_le _
    have hP : ∀ m, |K k m * z m l * (shc (a m - a l) - s) +
        (if m = k then c * u k k * z k l else 0)| ≤ 4 * (U k m * Z m l) := by
      intro m
      rw [hU, hZ, Matrix.of_apply, Matrix.of_apply]
      by_cases hm : m = k
      · subst hm
        rw [hKkk, ite_eq_left rfl, zero_mul, zero_mul, zero_add, sub_self, shc_zero, mul_one,
          abs_mul, abs_mul]
        have h0 : 0 ≤ |u m m| * (|z m l| * shc (a m - a l)) :=
          mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (shc_pos _).le)
        calc |c| * |u m m| * |z m l| ≤ s * |u m m| * |z m l| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
                (abs_nonneg _)
          _ = |u m m| * (|z m l| * shc (a m - a l)) := by ring
          _ ≤ 4 * (|u m m| * (|z m l| * shc (a m - a l))) := by linarith
      · rw [ite_eq_right hm, add_zero, hKkm k m (Ne.symm hm)]
        have hx : a k - a m ≠ 0 := sub_ne_zero.mpr (ha.ne (Ne.symm hm))
        have hxpos : 0 < |a k - a m| := abs_pos.mpr hx
        have key := abs_shc_add_sub_le (a k - a m) (a m - a l)
        rw [show a k - a m + (a m - a l) = a k - a l by ring] at key
        have e1 : |u k m / (a m - a k) * z m l * (shc (a m - a l) - s)| =
            |u k m| * |z m l| * |shc (a k - a l) - shc (a m - a l)| / |a k - a m| := by
          rw [abs_mul, abs_mul, abs_div, abs_sub_comm (a m) (a k), abs_sub_comm (shc (a m - a l))]
          ring
        rw [e1, div_le_iff₀ hxpos]
        calc |u k m| * |z m l| * |shc (a k - a l) - shc (a m - a l)| ≤
              |u k m| * |z m l| * (4 * |a k - a m| * (shc (a k - a m) * shc (a m - a l))) :=
              mul_le_mul_of_nonneg_left key (by positivity)
          _ = 4 * (|u k m| * shc (a k - a m) * (|z m l| * shc (a m - a l))) * |a k - a m| := by
              ring
    have hQ : ∀ m, |z k m * K m l * (s - shc (a k - a m)) -
        (if m = l then c * u l l * z k l else 0)| ≤ 4 * (Z k m * U m l) := by
      intro m
      rw [hU, hZ, Matrix.of_apply, Matrix.of_apply]
      by_cases hm : m = l
      · subst hm
        rw [hKkk, ite_eq_left rfl, mul_zero, zero_mul, zero_sub, abs_neg, sub_self, shc_zero, mul_one,
          abs_mul, abs_mul]
        calc |c| * |u m m| * |z k m| ≤ s * |u m m| * |z k m| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
                (abs_nonneg _)
          _ = |z k m| * shc (a k - a m) * |u m m| := by ring
          _ ≤ 4 * (|z k m| * shc (a k - a m) * |u m m|) := by
              have : 0 ≤ |z k m| * shc (a k - a m) * |u m m| :=
                mul_nonneg (mul_nonneg (abs_nonneg _) (shc_pos _).le) (abs_nonneg _)
              linarith
      · rw [ite_eq_right hm, sub_zero, hKkm m l hm]
        have hx : a m - a l ≠ 0 := sub_ne_zero.mpr (ha.ne hm)
        have hxpos : 0 < |a m - a l| := abs_pos.mpr hx
        have key := abs_shc_add_sub_le (a m - a l) (a k - a m)
        rw [show a m - a l + (a k - a m) = a k - a l by ring] at key
        have e1 : |z k m * (u m l / (a l - a m)) * (s - shc (a k - a m))| =
            |z k m| * |u m l| * |shc (a k - a l) - shc (a k - a m)| / |a m - a l| := by
          rw [abs_mul, abs_mul, abs_div, abs_sub_comm (a l) (a m)]
          ring
        rw [e1, div_le_iff₀ hxpos]
        calc |z k m| * |u m l| * |shc (a k - a l) - shc (a k - a m)| ≤
              |z k m| * |u m l| * (4 * |a m - a l| * (shc (a m - a l) * shc (a k - a m))) :=
              mul_le_mul_of_nonneg_left key (by positivity)
          _ = 4 * (|z k m| * shc (a k - a m) * (|u m l| * shc (a m - a l))) * |a m - a l| := by
              ring
    have eP : ∑ m, (K k m * z m l * (shc (a m - a l) - s) +
        (if m = k then c * u k k * z k l else 0)) =
        ∑ m, K k m * (shc (a m - a l) * z m l) - s * ∑ m, K k m * z m l + c * u k k * z k l := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun m _ => by ring
    have eQ : ∑ m, (z k m * K m l * (s - shc (a k - a m)) -
        (if m = l then c * u l l * z k l else 0)) =
        s * ∑ m, z k m * K m l - ∑ m, shc (a k - a m) * z k m * K m l - c * u l l * z k l := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun m _ => by ring
    have hval : frameDer (Matrix.diagonal a) u z k l =
        ∑ m, (K k m * z m l * (shc (a m - a l) - s) +
          (if m = k then c * u k k * z k l else 0)) +
        ∑ m, (z k m * K m l * (s - shc (a k - a m)) -
          (if m = l then c * u l l * z k l else 0)) := by
      rw [eP, eQ, hform]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
        frameL_diag_apply]
      ring
    rw [hval, Matrix.mul_apply, Matrix.mul_apply, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ => hP m
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ => hQ m
  have hY : ‖frameDer (Matrix.diagonal a) u z‖ ≤ 4 * ‖U * Z + Z * U‖ := by
    refine frob_norm_le_of_entry (by norm_num) fun k l => ?_
    have hnn : 0 ≤ (U * Z + Z * U) k l := by
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      exact add_nonneg (Finset.sum_nonneg fun m _ => mul_nonneg (hUnn _ _) (hZnn _ _))
        (Finset.sum_nonneg fun m _ => mul_nonneg (hZnn _ _) (hUnn _ _))
    rw [abs_of_nonneg hnn, Matrix.add_apply]
    exact hentry k l
  have hUF : ‖U‖ ≤ ‖frameL (Matrix.diagonal a) u‖ := by
    have := frob_norm_le_of_entry (X := U) (Y := frameL (Matrix.diagonal a) u) zero_le_one
      fun k m => by
        rw [one_mul, frameL_diag_apply, hU, Matrix.of_apply, abs_mul, abs_mul,
          abs_of_pos (shc_pos _), abs_abs, mul_comm]
    rwa [one_mul] at this
  have hZF : ‖Z‖ ≤ ‖frameL (Matrix.diagonal a) z‖ := by
    have := frob_norm_le_of_entry (X := Z) (Y := frameL (Matrix.diagonal a) z) zero_le_one
      fun k m => by
        rw [one_mul, frameL_diag_apply, hZ, Matrix.of_apply, abs_mul, abs_mul,
          abs_of_pos (shc_pos _), abs_abs, mul_comm]
    rwa [one_mul] at this
  have hsub : ‖U * Z + Z * U‖ ≤ ‖U‖ * ‖Z‖ + ‖Z‖ * ‖U‖ :=
    (norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul U Z)
      (Matrix.frobenius_norm_mul Z U))
  calc ‖frameDer (Matrix.diagonal a) u z‖ ≤ 4 * ‖U * Z + Z * U‖ := hY
    _ ≤ 4 * (‖U‖ * ‖Z‖ + ‖Z‖ * ‖U‖) := mul_le_mul_of_nonneg_left hsub (by norm_num)
    _ = 8 * (‖U‖ * ‖Z‖) := by ring
    _ ≤ 8 * (‖frameL (Matrix.diagonal a) u‖ * ‖frameL (Matrix.diagonal a) z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hUF hZF (norm_nonneg _) (norm_nonneg _))
          (by norm_num)
    _ = 8 * ‖frameL (Matrix.diagonal a) u‖ * ‖frameL (Matrix.diagonal a) z‖ := by ring

theorem norm_frameDer_diag (a : ι → ℝ) {u z : Matrix ι ι ℝ} (hu : uᵀ = u) :
    ‖frameDer (Matrix.diagonal a) u z‖ ≤
      8 * ‖frameL (Matrix.diagonal a) u‖ * ‖frameL (Matrix.diagonal a) z‖ := by
  obtain ⟨e, he_inj⟩ : ∃ e : ι → ℝ, Function.Injective e :=
    ⟨fun k => ((Fintype.equivFin ι k : ℕ) : ℝ), fun k l h =>
      (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective h))⟩
  have hpair : ∀ k l : ι, ∀ᶠ t in 𝓝[>] (0 : ℝ), k ≠ l → a k + t * e k ≠ a l + t * e l := by
    intro k l
    by_cases hkl : k = l
    · exact Filter.Eventually.of_forall fun t h => absurd hkl h
    · have hne : e k - e l ≠ 0 := sub_ne_zero.mpr (he_inj.ne hkl)
      set t0 := (a l - a k) / (e k - e l) with ht0
      have hmem : ({t0}ᶜ : Set ℝ) ∈ 𝓝[>] (0 : ℝ) := by
        by_cases h0 : t0 = 0
        · rw [h0]
          exact mem_of_superset self_mem_nhdsWithin fun t ht => ne_of_gt ht
        · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (Ne.symm h0))
      filter_upwards [hmem] with t ht _ heq
      apply ht
      show t = t0
      rw [ht0, eq_div_iff hne]
      linarith
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective fun k => a k + t * e k := by
    filter_upwards [Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr fun l =>
      hpair k l] with t ht
    intro k l hkl
    by_contra h
    exact ht k l h hkl
  have hcD : Continuous fun t : ℝ => Matrix.diagonal (fun k => a k + t * e k) := by
    have e2 : (fun t : ℝ => Matrix.diagonal (fun k => a k + t * e k)) =
        fun t => Matrix.diagonal a + t • Matrix.diagonal e :=
      funext fun t => (diagonal_add_smul a e t).symm
    rw [e2]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hf : Continuous fun t : ℝ =>
      ‖frameDer (Matrix.diagonal fun k => a k + t * e k) u z‖ := by
    have h1 : Continuous fun B : Matrix ι ι ℝ => fderiv ℝ (fun B => frameL B z) B :=
      (contDiff_frameL_left z (n := 2)).continuous_fderiv (by norm_num)
    exact ((h1.comp hcD).clm_apply continuous_const).norm
  have hg : Continuous fun t : ℝ =>
      8 * ‖frameL (Matrix.diagonal fun k => a k + t * e k) u‖ *
        ‖frameL (Matrix.diagonal fun k => a k + t * e k) z‖ := by
    have h1 : Continuous fun B : Matrix ι ι ℝ => frameL B u :=
      (contDiff_frameL_left u (n := 0)).continuous
    have h2 : Continuous fun B : Matrix ι ι ℝ => frameL B z :=
      (contDiff_frameL_left z (n := 0)).continuous
    exact (continuous_const.mul (h1.comp hcD).norm).mul (h2.comp hcD).norm
  have hlim := le_of_tendsto_of_tendsto ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((hg.tendsto 0).mono_left nhdsWithin_le_nhds)
    (hev.mono fun t ht => norm_frameDer_diag_inj ht hu)
  simp only [zero_mul, add_zero] at hlim
  exact hlim

theorem norm_frameDer_le {A u z : Matrix ι ι ℝ} (hA : Aᵀ = A) (hu : uᵀ = u) :
    ‖frameDer A u z‖ ≤ 8 * ‖frameL A u‖ * ‖frameL A z‖ := by
  obtain ⟨O, a, h1, h2, hAO, -⟩ := eq_orthogonal_diag hA
  have hu' : (Oᵀ * u * O)ᵀ = Oᵀ * u * O := by
    have := transpose_conj (O := Oᵀ) hu
    rwa [Matrix.transpose_transpose] at this
  have key := norm_frameDer_diag a (z := Oᵀ * z * O) hu'
  have e1 : frameDer A u z =
      O * frameDer (Matrix.diagonal a) (Oᵀ * u * O) (Oᵀ * z * O) * Oᵀ := by
    rw [← frameDer_conj h1 h2, conj_conj h2, conj_conj h2, ← hAO]
  have e2 : ∀ w, frameL A w = O * frameL (Matrix.diagonal a) (Oᵀ * w * O) * Oᵀ := fun w => by
    rw [← frameL_conj h1 h2, conj_conj h2, ← hAO]
  rw [e1, e2 u, e2 z, frob_norm_conj_orth h1, frob_norm_conj_orth h1, frob_norm_conj_orth h1]
  exact key

end Bost.Lafforgue.Geometry

namespace Bost.Lafforgue.SymGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem frameV_deriv_le (S : SymGroup ι) : ∃ C : ℝ, ∀ A v w : S.V,
    ‖S.frameV A (fderiv ℝ (fun B => ((S.frameV B).symm : S.V →L[ℝ] S.V)) A
      ((S.frameV A).symm v) w)‖ ≤ C * ‖v‖ * ‖w‖ := by
  refine ⟨8, fun A v w => ?_⟩
  set u := (S.frameV A).symm v with hu
  set z := (S.frameV A).symm w with hz
  have hΦ : Differentiable ℝ fun B => (S.frameV B : S.V →L[ℝ] S.V) :=
    (contDiff_frameV (n := 1)).differentiable one_ne_zero
  have hΨ : Differentiable ℝ fun B => ((S.frameV B).symm : S.V →L[ℝ] S.V) :=
    (contDiff_frameV_symm (n := 1)).differentiable one_ne_zero
  have hl : HasDerivAt (fun ε : ℝ => A + ε • u) u 0 := by
    have h := HasDerivAt.const_add A (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) u)
    simp only [id_eq, one_smul] at h
    exact h
  have hΦl := (hΦ A).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp only [zero_smul, add_zero])
  have hΨl := (hΨ A).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp only [zero_smul, add_zero])
  have hΦz : HasDerivAt (fun ε : ℝ => (S.frameV (A + ε • u) : S.V →L[ℝ] S.V) z)
      (fderiv ℝ (fun B => (S.frameV B : S.V →L[ℝ] S.V)) A u z) 0 := by
    refine (hΦl.clm_apply (hasDerivAt_const (0 : ℝ) z)).congr_deriv ?_
    simp only [Function.comp_apply, map_zero, add_zero]
  have hc := hΨl.clm_apply hΦz
  have hconst : HasDerivAt (fun ε : ℝ => ((S.frameV (A + ε • u)).symm : S.V →L[ℝ] S.V)
      ((S.frameV (A + ε • u) : S.V →L[ℝ] S.V) z)) 0 0 := by
    have e : (fun ε : ℝ => ((S.frameV (A + ε • u)).symm : S.V →L[ℝ] S.V)
        ((S.frameV (A + ε • u) : S.V →L[ℝ] S.V) z)) = fun _ => z := by
      funext ε
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    rw [e]
    exact hasDerivAt_const _ _
  have hsum := hc.unique hconst
  simp only [Function.comp_apply, zero_smul, add_zero, ContinuousLinearEquiv.coe_coe] at hsum
  rw [hz, ContinuousLinearEquiv.apply_symm_apply, ← hz] at hsum
  have hD : fderiv ℝ (fun B => ((S.frameV B).symm : S.V →L[ℝ] S.V)) A u w =
      -((S.frameV A).symm (fderiv ℝ (fun B => (S.frameV B : S.V →L[ℝ] S.V)) A u z)) :=
    eq_neg_of_add_eq_zero_left hsum
  rw [hD, map_neg, norm_neg, ContinuousLinearEquiv.apply_symm_apply]
  have hv := S.valL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hΦz
  have e : (⇑S.valL ∘ fun ε : ℝ => (S.frameV (A + ε • u) : S.V →L[ℝ] S.V) z) =
      fun ε => frameL (S.valL A + ε • S.valL u) (S.valL z) := by
    funext ε
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, valL_frameV, map_add,
      map_smul]
  rw [e] at hv
  have heq := hv.unique (hasDerivAt_frameL_line (S.valL A) (S.valL u) (S.valL z))
  rw [← norm_valL]
  refine (congrArg norm heq).trans_le ?_
  calc ‖frameDer (S.valL A) (S.valL u) (S.valL z)‖ ≤
        8 * ‖frameL (S.valL A) (S.valL u)‖ * ‖frameL (S.valL A) (S.valL z)‖ :=
        norm_frameDer_le (valL_symm A) (valL_symm u)
    _ = 8 * ‖v‖ * ‖w‖ := by
        rw [← norm_frameV, ← norm_frameV, hu, hz, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply]

end Bost.Lafforgue.SymGroup
