module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Bost.Asymptotic

theorem weight_bound_far {c s μ q m t : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 8) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc0 : 0 ≤ c) :
    1 / 64 ≤ c ^ 2 * ((1 - t) * m * (1 - 2 * μ) + t * (1 - 2 * μ * q)) ^ 2 +
      s ^ 2 * ((1 - t) * m + t) ^ 2 +
      (1 - q) * ((1 - t) + t * (2 * c * μ * Real.sqrt q)) ^ 2 := by
  have h1 : 0 ≤ c ^ 2 * ((1 - t) * m * (1 - 2 * μ) + t * (1 - 2 * μ * q)) ^ 2 := by positivity
  have h2 : 0 ≤ s ^ 2 * ((1 - t) * m + t) ^ 2 := by positivity
  have h3 : 0 ≤ t * (2 * c * μ * Real.sqrt q) := by positivity
  rcases le_total t (3 / 4) with ht | ht
  · have hC : 1 / 4 ≤ (1 - t) + t * (2 * c * μ * Real.sqrt q) := by linarith
    have h4 : (1 / 4 : ℝ) ^ 2 ≤ ((1 - t) + t * (2 * c * μ * Real.sqrt q)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hC 2
    have h5 : (7 / 8 : ℝ) * (1 / 4) ^ 2 ≤
        (1 - q) * ((1 - t) + t * (2 * c * μ * Real.sqrt q)) ^ 2 :=
      mul_le_mul (by linarith) h4 (by positivity) (by linarith)
    linarith
  · have hB : 3 / 4 ≤ (1 - t) * m + t := by
      have := mul_nonneg (sub_nonneg.mpr ht1) hm0
      linarith
    have hμq : μ * q ≤ 1 / 8 := (mul_le_of_le_one_left hq0 hμ1).trans hq
    have hA : 5 / 16 ≤ (1 - t) * m * (1 - 2 * μ) + t * (1 - 2 * μ * q) := by
      have h6 : (3 / 4 : ℝ) * (3 / 4) ≤ t * (1 - 2 * μ * q) :=
        mul_le_mul ht (by nlinarith) (by norm_num) ht0
      have h7 : (1 - t) * m ≤ 1 / 4 :=
        (mul_le_of_le_one_right (sub_nonneg.mpr ht1) hm1).trans (by linarith)
      have h8 : -((1 - t) * m) ≤ (1 - t) * m * (1 - 2 * μ) := by
        have h9 := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hm0) (show 0 ≤ 2 - 2 * μ by linarith)
        nlinarith
      linarith
    have h10 : c ^ 2 * (5 / 16) ^ 2 ≤
        c ^ 2 * ((1 - t) * m * (1 - 2 * μ) + t * (1 - 2 * μ * q)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hA 2) (sq_nonneg c)
    have h11 : s ^ 2 * (5 / 16) ^ 2 ≤ s ^ 2 * ((1 - t) * m + t) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) 2) (sq_nonneg s)
    have h12 : 0 ≤ (1 - q) * ((1 - t) + t * (2 * c * μ * Real.sqrt q)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith

theorem weight_bound_outer {c s μ q m t : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : c ^ 2 ≤ 1 / 8)
    (hq1 : q ≤ 1) (hm : 3 / 4 ≤ m) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / 64 ≤ c ^ 2 * ((1 - t) * m * (1 - 2 * μ) + t * (1 - 2 * μ * q)) ^ 2 +
      s ^ 2 * ((1 - t) * m + t) ^ 2 +
      (1 - q) * ((1 - t) + t * (2 * c * μ * Real.sqrt q)) ^ 2 := by
  have h1 : 0 ≤ c ^ 2 * ((1 - t) * m * (1 - 2 * μ) + t * (1 - 2 * μ * q)) ^ 2 := by positivity
  have h2 : 0 ≤ (1 - q) * ((1 - t) + t * (2 * c * μ * Real.sqrt q)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hB : 3 / 4 ≤ (1 - t) * m + t := by
    have h3 := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ht1)
    linarith
  have h4 : (7 / 8 : ℝ) * (3 / 4) ^ 2 ≤ s ^ 2 * ((1 - t) * m + t) ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) hB 2) (by positivity) (sq_nonneg s)
  linarith

theorem weight_bound_left {c s μ q m t : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 1 / 8) (hq1 : q ≤ 1) (hm : 3 / 4 ≤ m) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / 64 ≤ c ^ 2 * ((1 - t) * m * (1 - 2 * μ) + t * (1 - 2 * μ * q)) ^ 2 +
      s ^ 2 * ((1 - t) * m + t) ^ 2 +
      (1 - q) * ((1 - t) + t * (2 * c * μ * Real.sqrt q)) ^ 2 := by
  have h2 : 0 ≤ (1 - q) * ((1 - t) + t * (2 * c * μ * Real.sqrt q)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hB : 9 / 16 ≤ (1 - t) * m + t := by
    have h3 := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ht1)
    linarith
  have hμq : μ * q ≤ 1 / 8 := (mul_le_of_le_one_right hμ0 hq1).trans hμ
  have hA : 9 / 16 ≤ (1 - t) * m * (1 - 2 * μ) + t * (1 - 2 * μ * q) := by
    have h4 : (3 / 4 : ℝ) * (3 / 4) ≤ m * (1 - 2 * μ) :=
      mul_le_mul hm (by linarith) (by norm_num) (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr ht1)
    have h6 := mul_le_mul_of_nonneg_left (show 3 / 4 ≤ 1 - 2 * μ * q by nlinarith) ht0
    nlinarith
  have h7 : c ^ 2 * (9 / 16) ^ 2 ≤
      c ^ 2 * ((1 - t) * m * (1 - 2 * μ) + t * (1 - 2 * μ * q)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hA 2) (sq_nonneg c)
  have h8 : s ^ 2 * (9 / 16) ^ 2 ≤ s ^ 2 * ((1 - t) * m + t) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hB 2) (sq_nonneg s)
  nlinarith

theorem weight_bound_interval {q m t : ℝ} (hq : 1 / 8 ≤ q) (hq1 : q ≤ 1) (hm : 3 / 4 ≤ m)
    (hm1 : m ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / 16 ≤ (-((1 - t) * m) + t * (1 - 2 * q)) ^ 2 +
      (1 - q) * ((1 - t) + t * (2 * Real.sqrt q)) ^ 2 := by
  set r := t * (1 - q) with hr
  have e : -((1 - t) * m) + t * (1 - 2 * q) = (2 * r - 1) + (1 - t) * (1 - m) := by
    rw [hr]
    ring
  have h0 : 0 ≤ (1 - t) * (1 - m) := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hm1)
  have h1 : (1 - t) * (1 - m) ≤ 1 / 4 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hm1) (by linarith)).trans (by linarith)
  have h2 : 0 ≤ (1 - q) * ((1 - t) + t * (2 * Real.sqrt q)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  rw [e]
  rcases le_total r (1 / 4) with h | h
  · have h3 : (1 / 4 : ℝ) ^ 2 ≤ (-((2 * r - 1) + (1 - t) * (1 - m))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [neg_sq] at h3
    linarith
  rcases le_total (3 / 4) r with h' | h'
  · have h3 : (1 / 4 : ℝ) ^ 2 ≤ ((2 * r - 1) + (1 - t) * (1 - m)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    linarith
  · have h4 : 1 / 4 ≤ 1 - q := by
      have h5 : r ≤ 1 - q := mul_le_of_le_one_left (by linarith) ht1
      linarith
    have hs : 7 / 10 ≤ 2 * Real.sqrt q := by
      have h6 : 7 / 20 ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by nlinarith)
      linarith
    have h7 : 7 / 10 ≤ (1 - t) + t * (2 * Real.sqrt q) := by
      have h8 := mul_le_mul_of_nonneg_left hs ht0
      linarith
    have h9 : (1 / 4 : ℝ) * (7 / 10) ^ 2 ≤ (1 - q) * ((1 - t) + t * (2 * Real.sqrt q)) ^ 2 :=
      mul_le_mul h4 (pow_le_pow_left₀ (by norm_num) h7 2) (by positivity) (by linarith)
    have h10 := sq_nonneg ((2 * r - 1) + (1 - t) * (1 - m))
    linarith

theorem weight_bound_right {c s q m t : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hq : 1 / 8 ≤ q) (hq1 : q ≤ 1) (hm : 3 / 4 ≤ m) (hm1 : m ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / 64 ≤ c ^ 2 * ((1 - t) * m * (1 - 2 * 1) + t * (1 - 2 * 1 * q)) ^ 2 +
      s ^ 2 * ((1 - t) * m + t) ^ 2 +
      (1 - q) * ((1 - t) + t * (2 * c * 1 * Real.sqrt q)) ^ 2 := by
  have e : (1 - t) * m * (1 - 2 * 1) + t * (1 - 2 * 1 * q) =
      -((1 - t) * m) + t * (1 - 2 * q) := by
    ring
  have hB : 3 / 4 ≤ (1 - t) * m + t := by
    have h3 := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ht1)
    linarith
  have hC : c * ((1 - t) + t * (2 * Real.sqrt q)) ≤ (1 - t) + t * (2 * c * 1 * Real.sqrt q) := by
    have h4 := mul_le_of_le_one_left (sub_nonneg.mpr ht1) hc1
    nlinarith
  have hC0 : 0 ≤ c * ((1 - t) + t * (2 * Real.sqrt q)) := by
    have := sub_nonneg.mpr ht1
    positivity
  have h5 : (1 - q) * (c * ((1 - t) + t * (2 * Real.sqrt q))) ^ 2 ≤
      (1 - q) * ((1 - t) + t * (2 * c * 1 * Real.sqrt q)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC0 hC 2) (by linarith)
  have h6 := mul_le_mul_of_nonneg_left (weight_bound_interval hq hq1 hm hm1 ht0 ht1) (sq_nonneg c)
  have h7 : s ^ 2 * (3 / 4) ^ 2 ≤ s ^ 2 * ((1 - t) * m + t) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hB 2) (sq_nonneg s)
  rw [e]
  have h8 : (1 - q) * (c * ((1 - t) + t * (2 * Real.sqrt q))) ^ 2 =
      c ^ 2 * ((1 - q) * ((1 - t) + t * (2 * Real.sqrt q)) ^ 2) := by
    ring
  rw [mul_add] at h6
  nlinarith

end Bost.Asymptotic
