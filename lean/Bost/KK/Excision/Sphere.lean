module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public noncomputable section

open Real
open scoped unitInterval InnerProductSpace

namespace Bost.KK.Excision

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a b : V)

def chord (t : ℝ) : V := (1 - t) • a + t • b

def gapSum (t : ℝ) : ℝ := (1 - t) * (1 - ‖a‖ ^ 2) + t * (1 - ‖b‖ ^ 2)

def denom (t : ℝ) : ℝ := ‖chord a b t‖ ^ 2 + gapSum a b t

def arc (t : ℝ) : V := (√(denom a b t))⁻¹ • chord a b t

variable {a b} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : 0 ≤ ⟪a, b⟫_ℝ)

include ha hb hab

theorem half_le_denom (t : I) : 1 / 2 ≤ denom a b t := by
  have h0 := t.property.1
  have h1 : (t : ℝ) ≤ 1 := t.property.2
  have hx : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hy : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
  have h : ‖chord a b t‖ ^ 2 = (1 - (t : ℝ)) ^ 2 * ‖a‖ ^ 2 +
      2 * ((1 - t) * t * ⟪a, b⟫_ℝ) + (t : ℝ) ^ 2 * ‖b‖ ^ 2 := by
    rw [chord, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
    ring
  have hi : 0 ≤ (1 - (t : ℝ)) * t * ⟪a, b⟫_ℝ := mul_nonneg (mul_nonneg (by linarith) h0) hab
  have e1 : (1 - (t : ℝ)) ^ 2 * (1 - ‖a‖ ^ 2) ≤ (1 - t) * (1 - ‖a‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have e2 : (t : ℝ) ^ 2 * (1 - ‖b‖ ^ 2) ≤ t * (1 - ‖b‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have e3 : 1 / 2 ≤ (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 := by nlinarith [sq_nonneg (1 - 2 * (t : ℝ))]
  rw [denom, gapSum, h]
  nlinarith

theorem sqrt_denom_pos (t : I) : 0 < √(denom a b t) :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (half_le_denom ha hb hab t))

theorem arc_norm_sq (t : I) : ‖arc a b t‖ ^ 2 = 1 - gapSum a b t / denom a b t := by
  have h : 0 < denom a b t := lt_of_lt_of_le (by norm_num) (half_le_denom ha hb hab t)
  rw [arc, norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_pow, Real.sq_sqrt h.le, inv_mul_eq_div, eq_sub_iff_add_eq, ← add_div,
    show ‖chord a b t‖ ^ 2 + gapSum a b t = denom a b t from rfl, div_self h.ne']

omit hab [InnerProductSpace ℝ V] in
theorem gapSum_nonneg (t : I) : 0 ≤ gapSum a b t := by
  have hx : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hy : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
  exact add_nonneg (mul_nonneg (by have := t.property.2; linarith) (by linarith))
    (mul_nonneg t.property.1 (by linarith))

theorem arc_norm_le (t : I) : ‖arc a b t‖ ≤ 1 := by
  have h : ‖arc a b t‖ ^ 2 ≤ 1 := by
    rw [arc_norm_sq ha hb hab]
    exact sub_le_self _ (div_nonneg (gapSum_nonneg ha hb t)
      (le_trans (by norm_num) (half_le_denom ha hb hab t)))
  nlinarith [norm_nonneg (arc a b t)]

theorem one_sub_arc_le (t : I) :
    1 - ‖arc a b t‖ ^ 2 ≤ 2 * ((1 - ‖a‖ ^ 2) + (1 - ‖b‖ ^ 2)) := by
  have hx : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hy : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
  have h := half_le_denom ha hb hab t
  rw [arc_norm_sq ha hb hab, sub_sub_cancel, div_le_iff₀ (lt_of_lt_of_le (by norm_num) h)]
  have h1 : gapSum a b t ≤ (1 - ‖a‖ ^ 2) + (1 - ‖b‖ ^ 2) := by
    refine add_le_add (mul_le_of_le_one_left (by linarith) ?_)
      (mul_le_of_le_one_left (by linarith) t.property.2)
    have := t.property.1
    linarith
  nlinarith

theorem arc_dist_le (s t : I) : ‖arc a b s - arc a b t‖ ≤ 20 * |(s : ℝ) - t| := by
  have hd (u : I) := half_le_denom ha hb hab u
  have hp (u : I) := sqrt_denom_pos ha hb hab u
  have hlow (u : I) : 7 / 10 ≤ √(denom a b u) :=
    Real.le_sqrt_of_sq_le (le_trans (by norm_num) (hd u))
  have hc : ‖chord a b s - chord a b t‖ ≤ 2 * |(s : ℝ) - t| := by
    have he : chord a b s - chord a b t = ((s : ℝ) - t) • (b - a) := by
      simp only [chord]
      module
    rw [he, norm_smul, Real.norm_eq_abs, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (abs_nonneg _)
  have hn (u : I) : ‖chord a b u‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    have h0 := u.property.1
    have h1 : (u : ℝ) ≤ 1 := u.property.2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
    nlinarith [mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ 1 - u by linarith),
      mul_le_mul_of_nonneg_left hb h0]
  have hg : |gapSum a b s - gapSum a b t| ≤ |(s : ℝ) - t| := by
    have he : gapSum a b s - gapSum a b t = ((s : ℝ) - t) * (‖a‖ ^ 2 - ‖b‖ ^ 2) := by
      simp only [gapSum]
      ring
    rw [he, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ?_)
    have hx : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
    have hy : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
    constructor <;> nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  have hD : |denom a b s - denom a b t| ≤ 5 * |(s : ℝ) - t| := by
    have h1 : |‖chord a b s‖ ^ 2 - ‖chord a b t‖ ^ 2| ≤ 4 * |(s : ℝ) - t| := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have h2 := (abs_norm_sub_norm_le (chord a b s) (chord a b t)).trans hc
      have h3 := add_le_add (hn s) (hn t)
      have h4 := abs_nonneg ((s : ℝ) - t)
      nlinarith [abs_nonneg (‖chord a b s‖ - ‖chord a b t‖),
        add_nonneg (norm_nonneg (chord a b s)) (norm_nonneg (chord a b t))]
    have he : denom a b s - denom a b t =
        (‖chord a b s‖ ^ 2 - ‖chord a b t‖ ^ 2) + (gapSum a b s - gapSum a b t) := by
      simp only [denom]
      ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith)
  have hr : |√(denom a b t) - √(denom a b s)| ≤ 5 * |(s : ℝ) - t| := by
    have he : (√(denom a b t) - √(denom a b s)) * (√(denom a b t) + √(denom a b s)) =
        denom a b t - denom a b s := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (le_trans (by norm_num) (hd t)),
        Real.sq_sqrt (le_trans (by norm_num) (hd s))]
    have h1 : |√(denom a b t) - √(denom a b s)| ≤ |denom a b t - denom a b s| := by
      rw [← he, abs_mul]
      refine le_mul_of_one_le_right (abs_nonneg _) (le_trans ?_ (le_abs_self _))
      have := hlow s
      have := hlow t
      linarith
    exact h1.trans (by rwa [abs_sub_comm])
  have hinv : |(√(denom a b s))⁻¹ - (√(denom a b t))⁻¹| ≤ 11 * |(s : ℝ) - t| := by
    rw [inv_sub_inv (hp s).ne' (hp t).ne', abs_div, abs_mul, abs_of_pos (hp s),
      abs_of_pos (hp t), div_le_iff₀ (mul_pos (hp s) (hp t))]
    have h1 : 49 / 100 ≤ √(denom a b s) * √(denom a b t) := by
      have := mul_le_mul (hlow s) (hlow t) (by norm_num) (hp s).le
      linarith
    have h2 := abs_nonneg ((s : ℝ) - t)
    nlinarith
  have he : arc a b s - arc a b t = (√(denom a b s))⁻¹ • (chord a b s - chord a b t) +
      ((√(denom a b s))⁻¹ - (√(denom a b t))⁻¹) • chord a b t := by
    simp only [arc]
    module
  have hb2 : (√(denom a b s))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (hp s) (by norm_num)]
    exact le_trans (by norm_num) (hlow s)
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hp s).le), Real.norm_eq_abs]
  have h1 := mul_le_mul hb2 hc (norm_nonneg _) zero_le_two
  have h2 := mul_le_mul hinv (hn t) (norm_nonneg _) (by positivity)
  have h3 := abs_nonneg ((s : ℝ) - t)
  linarith

omit ha hb hab in
theorem arc_zero : arc a b 0 = a := by
  have h : denom a b 0 = 1 := by simp [denom, chord, gapSum]
  rw [arc, h, Real.sqrt_one, inv_one, one_smul]
  simp [chord]

omit ha hb hab in
theorem arc_one : arc a b 1 = b := by
  have h : denom a b 1 = 1 := by simp [denom, chord, gapSum]
  rw [arc, h, Real.sqrt_one, inv_one, one_smul]
  simp [chord]

end Bost.KK.Excision
