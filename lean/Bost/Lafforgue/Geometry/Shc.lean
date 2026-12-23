module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open Set

namespace Bost.Lafforgue.Geometry

noncomputable def shc (x : ℝ) : ℝ := if x = 0 then 1 else Real.sinh x / x

theorem shc_zero : shc 0 = 1 := by simp [shc]

theorem shc_of_ne {x : ℝ} (hx : x ≠ 0) : shc x = Real.sinh x / x := by simp [shc, hx]

theorem hasSum_shc (x : ℝ) :
    HasSum (fun n : ℕ => x ^ (2 * n) / ((2 * n + 1).factorial : ℝ)) (shc x) := by
  by_cases hx : x = 0
  · subst hx
    rw [shc_zero]
    have h := hasSum_single (f := fun n : ℕ => (0 : ℝ) ^ (2 * n) / ((2 * n + 1).factorial : ℝ)) 0
      (fun n hn => by simp [hn])
    simpa using h
  · rw [shc_of_ne hx]
    have h := (Real.hasSum_sinh x).div_const x
    convert h using 1
    funext n
    rw [pow_succ]
    field_simp

theorem shc_le_shc {x y : ℝ} (h : |x| ≤ |y|) : shc x ≤ shc y := by
  refine hasSum_le (fun n => ?_) (hasSum_shc x) (hasSum_shc y)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [pow_mul, pow_mul]
  apply pow_le_pow_left₀ (sq_nonneg x)
  rw [← sq_abs x, ← sq_abs y]
  exact pow_le_pow_left₀ (abs_nonneg x) h 2

theorem one_le_shc (x : ℝ) : 1 ≤ shc x := by
  rw [← shc_zero]
  exact shc_le_shc (by simp)

theorem shc_pos (x : ℝ) : 0 < shc x := lt_of_lt_of_le one_pos (one_le_shc x)

theorem shc_neg (x : ℝ) : shc (-x) = shc x :=
  le_antisymm (shc_le_shc (by rw [abs_neg])) (shc_le_shc (by rw [abs_neg]))

theorem shc_abs (x : ℝ) : shc |x| = shc x :=
  le_antisymm (shc_le_shc (by rw [abs_abs])) (shc_le_shc (by rw [abs_abs]))

theorem monotoneOn_of_hasDerivAt_nonneg' {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (h : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_deriv_nonneg hD (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hf x (interior_subset hx)).deriv]
      exact h x (interior_subset hx))

theorem sinh_mul_le {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc : 0 ≤ c) :
    Real.sinh (t * c) ≤ t * Real.sinh c := by
  have hm : MonotoneOn (fun x => t * Real.sinh x - Real.sinh (t * x)) (Ici 0) := by
    refine monotoneOn_of_hasDerivAt_nonneg' (convex_Ici 0)
      (f' := fun x => t * Real.cosh x - Real.cosh (t * x) * (t * 1)) (fun x _ => ?_) (fun x hx => ?_)
    · exact ((Real.hasDerivAt_sinh x).const_mul t).sub
        (((hasDerivAt_id x).const_mul t).sinh)
    · have : Real.cosh (t * x) ≤ Real.cosh x := by
        rw [Real.cosh_le_cosh, abs_mul, abs_of_nonneg ht0]
        exact mul_le_of_le_one_left (abs_nonneg x) ht1
      nlinarith
  have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hc) hc
  simp only [Real.sinh_zero, mul_zero, sub_zero] at this
  linarith

theorem sinh_ratio_mono {t x y : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hx : 0 < x) (hxy : x ≤ y) :
    Real.sinh x * Real.sinh (t * y) ≤ Real.sinh y * Real.sinh (t * x) := by
  have hG : ∀ z, 0 ≤ z → 0 ≤ Real.cosh z * Real.sinh (t * z) - t * Real.sinh z * Real.cosh (t * z) := by
    have hm : MonotoneOn (fun z => Real.cosh z * Real.sinh (t * z) -
        t * Real.sinh z * Real.cosh (t * z)) (Ici 0) := by
      refine monotoneOn_of_hasDerivAt_nonneg' (convex_Ici 0)
        (f' := fun z => (Real.sinh z * Real.sinh (t * z) + Real.cosh z * (Real.cosh (t * z) * (t * 1))) -
          (t * Real.cosh z * Real.cosh (t * z) + t * Real.sinh z * (Real.sinh (t * z) * (t * 1))))
        (fun z _ => ?_) (fun z hz => ?_)
      · exact ((Real.hasDerivAt_cosh z).mul ((hasDerivAt_id z).const_mul t).sinh).sub
          (((Real.hasDerivAt_sinh z).const_mul t).mul ((hasDerivAt_id z).const_mul t).cosh)
      · have h1 : 0 ≤ Real.sinh z := Real.sinh_nonneg_iff.mpr hz
        have h2 : 0 ≤ Real.sinh (t * z) := Real.sinh_nonneg_iff.mpr (mul_nonneg ht0.le hz)
        have h3 : 0 ≤ 1 - t ^ 2 := by nlinarith
        have := mul_nonneg (mul_nonneg h3 h1) h2
        nlinarith
    intro z hz
    have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz) hz
    simpa using this
  have hpos : ∀ z, 0 < z → 0 < Real.sinh (t * z) := fun z hz =>
    Real.sinh_pos_iff.mpr (mul_pos ht0 hz)
  have hm : MonotoneOn (fun z => Real.sinh z / Real.sinh (t * z)) (Ioi 0) := by
    refine monotoneOn_of_hasDerivAt_nonneg' (convex_Ioi 0)
      (f' := fun z => (Real.cosh z * Real.sinh (t * z) - Real.sinh z * (Real.cosh (t * z) * (t * 1))) /
        Real.sinh (t * z) ^ 2) (fun z hz => ?_) (fun z hz => ?_)
    · exact (Real.hasDerivAt_sinh z).div ((hasDerivAt_id z).const_mul t).sinh (hpos z hz).ne'
    · apply div_nonneg _ (sq_nonneg _)
      have := hG z (le_of_lt hz)
      nlinarith
  have := hm hx (lt_of_lt_of_le hx hxy) hxy
  simp only at this
  rw [div_le_div_iff₀ (hpos x hx) (hpos y (lt_of_lt_of_le hx hxy))] at this
  linarith

theorem shc_le_ratio_mul_shc {t c δ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hc : 0 < c) (hδ : |δ| ≤ c) :
    shc δ ≤ t * Real.sinh c / Real.sinh (t * c) * shc (t * δ) := by
  have hsc : 0 < Real.sinh (t * c) := Real.sinh_pos_iff.mpr (mul_pos ht0 hc)
  have hK : 1 ≤ t * Real.sinh c / Real.sinh (t * c) := by
    rw [le_div_iff₀ hsc, one_mul]
    exact sinh_mul_le ht0.le ht1 hc.le
  by_cases h0 : δ = 0
  · subst h0
    rw [mul_zero, shc_zero, mul_one]
    exact hK
  · rw [← shc_abs δ, ← shc_abs (t * δ), abs_mul, abs_of_pos ht0]
    have hd : 0 < |δ| := abs_pos.mpr h0
    rw [shc_of_ne hd.ne', shc_of_ne (mul_pos ht0 hd).ne']
    have hr := sinh_ratio_mono ht0 ht1 hd hδ
    have hsd : 0 < Real.sinh (t * |δ|) := Real.sinh_pos_iff.mpr (mul_pos ht0 hd)
    rw [div_le_iff₀ hd]
    rw [show t * Real.sinh c / Real.sinh (t * c) * (Real.sinh (t * |δ|) / (t * |δ|)) * |δ| =
      Real.sinh c * Real.sinh (t * |δ|) / Real.sinh (t * c) by field_simp]
    rw [le_div_iff₀ hsc]
    linarith

end Bost.Lafforgue.Geometry
