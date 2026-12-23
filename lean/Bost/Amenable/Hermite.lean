module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

noncomputable section
open MeasureTheory Real Polynomial
open scoped Nat

namespace Bost.Amenable

def herm : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => 2 * X * herm n - derivative (herm n)

theorem herm_zero : herm 0 = 1 := rfl

theorem herm_succ (n : ℕ) : herm (n + 1) = 2 * X * herm n - derivative (herm n) := rfl

theorem derivative_herm_succ (n : ℕ) :
    derivative (herm (n + 1)) = C (2 * ((n : ℝ) + 1)) * herm n := by
  induction n with
  | zero =>
    simp only [herm_succ, herm_zero, derivative_one, sub_zero, mul_one, derivative_mul,
      derivative_ofNat, zero_mul, derivative_X, zero_add, Nat.cast_zero]
    simp [map_ofNat]
  | succ n ih =>
    have hd : derivative (derivative (herm (n + 1))) = C (2 * ((n : ℝ) + 1)) * derivative (herm n) := by
      rw [ih, derivative_mul, derivative_C, zero_mul, zero_add]
    rw [herm_succ (n + 1), derivative_sub, derivative_mul, derivative_mul, hd, ih, derivative_ofNat,
      derivative_X, herm_succ n]
    simp only [zero_mul, zero_add, mul_one, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one,
      map_ofNat, map_natCast]
    ring

theorem integrable_eval_mul_gauss (p : ℝ[X]) :
    Integrable (fun t : ℝ => p.eval t * Real.exp (-t ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (ae_of_all _ fun t => ?_)
    simp [add_mul]
  | monomial n a =>
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := n)
      (by have := n.cast_nonneg (α := ℝ); linarith)
    refine (h.const_mul a).congr (ae_of_all _ fun t => ?_)
    simp only [Real.rpow_natCast, eval_monomial, neg_mul, one_mul]
    ring

def gaussL (p : ℝ[X]) : ℝ := ∫ t, p.eval t * Real.exp (-t ^ 2)

theorem gaussL_add (p q : ℝ[X]) : gaussL (p + q) = gaussL p + gaussL q := by
  unfold gaussL
  rw [← integral_add (integrable_eval_mul_gauss p) (integrable_eval_mul_gauss q)]
  congr 1; funext t; simp [add_mul]

theorem gaussL_sub (p q : ℝ[X]) : gaussL (p - q) = gaussL p - gaussL q := by
  unfold gaussL
  rw [← integral_sub (integrable_eval_mul_gauss p) (integrable_eval_mul_gauss q)]
  congr 1; funext t; simp [sub_mul]

theorem gaussL_C_mul (a : ℝ) (p : ℝ[X]) : gaussL (C a * p) = a * gaussL p := by
  unfold gaussL
  rw [← integral_const_mul]
  congr 1; funext t; simp [mul_assoc]

theorem gaussL_zero : gaussL 0 = 0 := by simp [gaussL]

theorem gaussL_one : gaussL 1 = √π := by
  unfold gaussL
  have h := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at h
  simpa using h

theorem gaussL_derivative (p : ℝ[X]) : gaussL (derivative p) = gaussL (2 * X * p) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => p.eval t * Real.exp (-t ^ 2))
      ((derivative p).eval t * Real.exp (-t ^ 2) - (2 * X * p).eval t * Real.exp (-t ^ 2)) t := by
    intro t
    have h1 := p.hasDerivAt t
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (Real.exp (-t ^ 2) * (-(2 * t))) t := by
      have := ((hasDerivAt_pow 2 t).neg).exp
      convert this using 1
      simp
    convert h1.mul h2 using 1
    simp only [eval_mul, eval_X, eval_ofNat]
    ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((integrable_eval_mul_gauss _).sub (integrable_eval_mul_gauss _)) (integrable_eval_mul_gauss p)
  rw [integral_sub (integrable_eval_mul_gauss _) (integrable_eval_mul_gauss _)] at h0
  unfold gaussL
  linarith

theorem gaussL_herm_succ_mul (n : ℕ) (q : ℝ[X]) :
    gaussL (herm (n + 1) * q) = gaussL (herm n * derivative q) := by
  have h := gaussL_derivative (herm n * q)
  have e : herm (n + 1) * q = 2 * X * (herm n * q) - derivative (herm n) * q := by
    rw [herm_succ]; ring
  rw [e, gaussL_sub, ← h, derivative_mul, gaussL_add]
  ring

theorem gaussL_herm_mul_herm (m n : ℕ) :
    gaussL (herm m * herm n) = if m = n then 2 ^ n * (n ! : ℝ) * √π else 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [herm_zero, gaussL_one]
    | succ k =>
      rw [mul_comm, gaussL_herm_succ_mul, herm_zero, derivative_one, mul_zero, gaussL_zero]
      simp
  | succ j ih =>
    cases n with
    | zero =>
      rw [gaussL_herm_succ_mul, herm_zero, derivative_one, mul_zero, gaussL_zero]
      simp
    | succ k =>
      rw [gaussL_herm_succ_mul, derivative_herm_succ, mul_left_comm, gaussL_C_mul, ih k]
      by_cases hjk : j = k
      · subst hjk
        simp only [ite_true, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
      · simp [hjk]

def hermNorm (n : ℕ) : ℝ := (√(2 ^ n * (n ! : ℝ) * √π))⁻¹

theorem hermNorm_sq (n : ℕ) : hermNorm n ^ 2 * (2 ^ n * (n ! : ℝ) * √π) = 1 := by
  have hpos : 0 < 2 ^ n * (n ! : ℝ) * √π := by
    have := Nat.factorial_pos n
    have : (0 : ℝ) < √π := Real.sqrt_pos.2 Real.pi_pos
    positivity
  unfold hermNorm
  rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

def hermFun (n : ℕ) (t : ℝ) : ℝ := hermNorm n * (herm n).eval t * Real.exp (-(t ^ 2 / 2))

theorem hermFun_mul_hermFun (m n : ℕ) (t : ℝ) :
    hermFun m t * hermFun n t = hermNorm m * hermNorm n * ((herm m * herm n).eval t * Real.exp (-t ^ 2)) := by
  unfold hermFun
  have : Real.exp (-(t ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)) = Real.exp (-t ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [eval_mul]
  calc _ = hermNorm m * hermNorm n * ((herm m).eval t * (herm n).eval t *
        (Real.exp (-(t ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)))) := by ring
    _ = _ := by rw [this]

theorem integrable_hermFun_mul (m n : ℕ) : Integrable (fun t => hermFun m t * hermFun n t) := by
  simp_rw [hermFun_mul_hermFun]
  exact (integrable_eval_mul_gauss _).const_mul _

theorem integral_hermFun_mul (m n : ℕ) :
    ∫ t, hermFun m t * hermFun n t = if m = n then 1 else 0 := by
  simp_rw [hermFun_mul_hermFun]
  rw [integral_const_mul]
  change _ * gaussL _ = _
  rw [gaussL_herm_mul_herm]
  by_cases h : m = n
  · subst h
    simp only [ite_true]
    rw [← hermNorm_sq m]
    ring
  · simp [h]

theorem hermNorm_succ (n : ℕ) : hermNorm n = √(2 * ((n : ℝ) + 1)) * hermNorm (n + 1) := by
  unfold hermNorm
  have hpos : 0 < 2 ^ n * (n ! : ℝ) * √π := by
    have := Nat.factorial_pos n
    have : (0 : ℝ) < √π := Real.sqrt_pos.2 Real.pi_pos
    positivity
  have h2 : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by positivity
  rw [show 2 ^ (n + 1) * ((n + 1) ! : ℝ) * √π = (2 * ((n : ℝ) + 1)) * (2 ^ n * (n ! : ℝ) * √π) by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; push_cast; ring]
  rw [Real.sqrt_mul h2, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne',
    one_mul]

theorem X_mul_herm_succ (n : ℕ) :
    X * herm (n + 1) = C (1 / 2) * herm (n + 2) + C ((n : ℝ) + 1) * herm n := by
  rw [herm_succ (n + 1), derivative_herm_succ]
  have : (C (1 / 2) : ℝ[X]) * 2 = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
  simp only [map_mul, map_ofNat]
  linear_combination (-(X * herm (n + 1)) + C ((n : ℝ) + 1) * herm n) * this

theorem X_mul_herm_zero : X * herm 0 = C (1 / 2) * herm 1 := by
  rw [herm_succ, herm_zero, derivative_one, sub_zero, mul_one]
  have : (C (1 / 2) : ℝ[X]) * 2 = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
  linear_combination (-X) * this

theorem sqrt_half {x : ℝ} (hx : 0 ≤ x) : √(x / 2) = √(2 * x) / 2 := by
  rw [show x / 2 = (2 * x) / 2 ^ 2 by ring, Real.sqrt_div (by positivity),
    Real.sqrt_sq (by norm_num)]

theorem hermNorm_succ' (n : ℕ) : hermNorm (n + 1) = √(2 * ((n : ℝ) + 2)) * hermNorm (n + 2) := by
  rw [hermNorm_succ (n + 1)]; push_cast; ring_nf

theorem mul_hermFun_succ (n : ℕ) (t : ℝ) :
    t * hermFun (n + 1) t =
      √(((n : ℝ) + 2) / 2) * hermFun (n + 2) t + √(((n : ℝ) + 1) / 2) * hermFun n t := by
  have e := congrArg (eval t) (X_mul_herm_succ n)
  simp only [eval_mul, eval_X, eval_add, eval_C] at e
  unfold hermFun
  rw [sqrt_half (by positivity), sqrt_half (by positivity), hermNorm_succ n, hermNorm_succ' n]
  have hp : √(2 * ((n : ℝ) + 1)) ^ 2 = 2 * ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
  linear_combination (√(2 * ((n : ℝ) + 2)) * hermNorm (n + 2) * Real.exp (-(t ^ 2 / 2))) * e +
    (-(√(2 * ((n : ℝ) + 2)) * hermNorm (n + 2) * (herm n).eval t * Real.exp (-(t ^ 2 / 2))) / 2) * hp

theorem mul_hermFun_zero (t : ℝ) : t * hermFun 0 t = √(1 / 2) * hermFun 1 t := by
  unfold hermFun
  rw [show (1 : ℝ) / 2 = 1 / 2 from rfl, sqrt_half (by norm_num), hermNorm_succ 0]
  simp only [herm_succ, herm_zero, derivative_one, sub_zero, mul_one, eval_one, eval_mul, eval_X,
    eval_ofNat, Nat.cast_zero, zero_add]
  ring

theorem hasDerivAt_herm_gauss (p : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun t => p.eval t * Real.exp (-(t ^ 2 / 2)))
      (((derivative p).eval t - t * p.eval t) * Real.exp (-(t ^ 2 / 2))) t := by
  have h1 := p.hasDerivAt t
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) (Real.exp (-(t ^ 2 / 2)) * (-t)) t := by
    have := (((hasDerivAt_pow 2 t).div_const 2).neg).exp
    convert this using 1
    simp
  convert h1.mul h2 using 1
  ring

theorem hasDerivAt_hermFun_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (hermFun (n + 1))
      (√(((n : ℝ) + 1) / 2) * hermFun n t - √(((n : ℝ) + 2) / 2) * hermFun (n + 2) t) t := by
  have h := (hasDerivAt_herm_gauss (herm (n + 1)) t).const_mul (hermNorm (n + 1))
  have hf : hermFun (n + 1) = fun t => hermNorm (n + 1) * ((herm (n + 1)).eval t *
      Real.exp (-(t ^ 2 / 2))) := by
    funext t; unfold hermFun; ring
  rw [hf]
  convert h using 1
  have e := congrArg (eval t) (X_mul_herm_succ n)
  simp only [eval_mul, eval_X, eval_add, eval_C] at e
  have d := congrArg (eval t) (derivative_herm_succ n)
  simp only [eval_mul, eval_C] at d
  unfold hermFun
  rw [sqrt_half (by positivity), sqrt_half (by positivity), hermNorm_succ n, hermNorm_succ' n, d]
  have hp : √(2 * ((n : ℝ) + 1)) ^ 2 = 2 * ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
  linear_combination (√(2 * ((n : ℝ) + 2)) * hermNorm (n + 2) * Real.exp (-(t ^ 2 / 2))) * e +
    (√(2 * ((n : ℝ) + 2)) * hermNorm (n + 2) * (herm n).eval t * Real.exp (-(t ^ 2 / 2)) / 2) * hp

theorem hasDerivAt_hermFun_zero (t : ℝ) :
    HasDerivAt (hermFun 0) (-(√(1 / 2) * hermFun 1 t)) t := by
  have h := (hasDerivAt_herm_gauss (herm 0) t).const_mul (hermNorm 0)
  have hf : hermFun 0 = fun t => hermNorm 0 * ((herm 0).eval t * Real.exp (-(t ^ 2 / 2))) := by
    funext t; unfold hermFun; ring
  rw [hf]
  convert h using 1
  rw [← mul_hermFun_zero]
  unfold hermFun
  simp [herm_zero]
  ring

end Bost.Amenable
