module

public import Bost.Graph.Bott.Defect.Step

public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Matrix

namespace Bost.Graph.Bott

open Bost.TopK Bost.Spec

universe v

theorem defect_bott_bound : ∃ β : ℝ, 1 ≤ β ∧ ∀ r : Fin (BottData.d ℂ) → ℝ,
    ‖BottData.Y (𝕜 := ℂ) r - 1‖ ≤ β ∧ ‖BottData.Y' (𝕜 := ℂ) r - 1‖ ≤ β := by
  have hc : Continuous fun r : Fin (BottData.d ℂ) → ℝ =>
      (∑ i, ∑ j, ‖(BottData.Y (𝕜 := ℂ) r - 1) i j‖) +
        ∑ i, ∑ j, ‖(BottData.Y' (𝕜 := ℂ) r - 1) i j‖ := by
    refine Continuous.add ?_ ?_ <;>
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    · exact (((BottData.cont_Y (𝕜 := ℂ)).sub continuous_const).matrix_elem i j).norm
    · exact (((BottData.cont_Y' (𝕜 := ℂ)).sub continuous_const).matrix_elem i j).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin (BottData.d ℂ) → ℝ) 1).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 1 C, le_max_left _ _, fun r => ?_⟩
  have hm := le_max_right 1 C
  have hm' := le_max_left 1 C
  by_cases hr : ‖r‖ ≤ 1
  · have h : (∑ i, ∑ j, ‖(BottData.Y (𝕜 := ℂ) r - 1) i j‖) +
        ∑ i, ∑ j, ‖(BottData.Y' (𝕜 := ℂ) r - 1) i j‖ ≤ C :=
      (Real.le_norm_self _).trans (hC r (mem_closedBall_zero_iff.mpr hr))
    have h1 := Ell1.matrix_norm_le_sum (BottData.Y (𝕜 := ℂ) r - 1)
    have h2 := Ell1.matrix_norm_le_sum (BottData.Y' (𝕜 := ℂ) r - 1)
    have h3 : 0 ≤ ∑ i, ∑ j, ‖(BottData.Y (𝕜 := ℂ) r - 1) i j‖ := by positivity
    have h4 : 0 ≤ ∑ i, ∑ j, ‖(BottData.Y' (𝕜 := ℂ) r - 1) i j‖ := by positivity
    exact ⟨by linarith, by linarith⟩
  · push Not at hr
    rw [BottData.one_of_large r hr.le, BottData.one_of_large' r hr.le, sub_self, norm_zero]
    exact ⟨by linarith, by linarith⟩

theorem towerDefect : TowerDefect.{v} := by
  obtain ⟨β, hβ, hY⟩ := defect_bott_bound
  intro m
  induction m with
  | zero =>
    refine ⟨1, ?_⟩
    intro R _ _ _ ι _ _ ρ a sh x _
    show ‖a‖ ≤ _ ∧ ‖a - a * a‖ ≤ _
    have ha := norm_nonneg a
    have hd := norm_nonneg (a - a * a)
    simp only [Nat.cast_one, one_mul, pow_one]
    exact ⟨by linarith, le_mul_of_one_le_left hd (by linarith)⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨⌈88 * (5 * β) ^ 6⌉₊ * (1 + c) ^ 13 + 13 * c, ?_⟩
    intro R _ _ _ ι _ _ ρ a sh x hx
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hv1, hv2⟩ := hc ρ a sh (pairLeft x) hx0
    have hHp : ∀ κ : Idx ι k, Psi ((bottParam ρ x).2 - sh k (orig k κ)) ≠ 1 →
        1 < |(bottParam ρ x).2 - sh k (orig k κ)| := by
      intro κ h
      by_contra h'
      push Not at h'
      exact h (ramp_of_ge (by linarith))
    have hloc : ∀ κ : Idx ι k, 1 < |(bottParam ρ x).2 - sh k (orig k κ)| →
        (ramp (sh k (orig k κ) - (bottParam ρ x).2) = 0 ∧
          ∀ μ, (tower ρ a sh k (pairLeft x) κ μ ≠ 0 ∨ tower ρ a sh k (pairLeft x) μ κ ≠ 0) →
            ramp (sh k (orig k μ) - (bottParam ρ x).2) = 0) ∨
        (ramp (sh k (orig k κ) - (bottParam ρ x).2) = 1 ∧
          ∀ μ, (tower ρ a sh k (pairLeft x) κ μ ≠ 0 ∨ tower ρ a sh k (pairLeft x) μ κ ≠ 0) →
            ramp (sh k (orig k μ) - (bottParam ρ x).2) = 1) := by
      intro κ hκ
      have hn : ∀ μ, (tower ρ a sh k (pairLeft x) κ μ ≠ 0 ∨ tower ρ a sh k (pairLeft x) μ κ ≠ 0) →
          |sh k (orig k κ) - sh k (orig k μ)| < 1 / 2 := by
        rintro μ (h | h)
        · exact hx1 κ μ h
        · rw [abs_sub_comm]
          exact hx1 μ κ h
      rcases lt_abs.mp hκ with h | h
      · refine Or.inl ⟨ramp_of_le (by linarith), fun μ hμ => ramp_of_le ?_⟩
        have := abs_lt.mp (hn μ hμ)
        linarith [this.1]
      · refine Or.inr ⟨ramp_of_ge (by linarith), fun μ hμ => ramp_of_ge ?_⟩
        have := abs_lt.mp (hn μ hμ)
        linarith [this.2]
    obtain ⟨k1, k2⟩ := defect_step (κ := Idx ι k) hβ (BottData.mul_Y' (bottParam ρ x).1)
      (BottData.Y'_mul (bottParam ρ x).1) (hY (bottParam ρ x).1).1 (hY (bottParam ρ x).1).2
      (tower ρ a sh k (pairLeft x)) (fun κ => ramp (sh k (orig k κ) - (bottParam ρ x).2))
      (fun κ => Psi ((bottParam ρ x).2 - sh k (orig k κ))) (fun _ => ramp_nonneg _)
      (fun _ => ramp_le_one _) (fun _ => ramp_nonneg _) (fun _ => ramp_le_one _)
      (fun κ => 1 < |(bottParam ρ x).2 - sh k (orig k κ)|) hHp hloc
    have hx1' : (1 : ℝ) ≤ 1 + ‖a‖ := by linarith [norm_nonneg a]
    have hX1 : (1 : ℝ) ≤ (1 + ‖a‖) ^ c := one_le_pow₀ hx1'
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hc1 : (1 : ℝ) ≤ 1 + c := by linarith
    have hβ0 : 0 ≤ β := by linarith
    have hs : 1 + ‖tower ρ a sh k (pairLeft x)‖ ≤ (1 + c) * (1 + ‖a‖) ^ c := by
      have := hv1
      linarith
    have hΛ0 : 0 ≤ 5 * β * (1 + ‖tower ρ a sh k (pairLeft x)‖) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hΛ : 5 * β * (1 + ‖tower ρ a sh k (pairLeft x)‖) ^ 2 ≤
        5 * β * ((1 + c) * (1 + ‖a‖) ^ c) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (by linarith)
    have hL1 : 1 ≤ 5 * β * ((1 + c) * (1 + ‖a‖) ^ c) ^ 2 := by
      have : 1 ≤ ((1 + (c : ℝ)) * (1 + ‖a‖) ^ c) ^ 2 :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le hc1 hX1)
      nlinarith
    have hL : (5 * β * ((1 + c) * (1 + ‖a‖) ^ c) ^ 2) ^ 6 =
        (5 * β) ^ 6 * (1 + c) ^ 12 * ((1 + ‖a‖) ^ c) ^ 12 := by ring
    have hA' : 88 * (5 * β) ^ 6 * (1 + (c : ℝ)) ^ 13 ≤
        ((⌈88 * (5 * β) ^ 6⌉₊ * (1 + c) ^ 13 + 13 * c : ℕ) : ℝ) := by
      push_cast
      have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil (88 * (5 * β) ^ 6))
        (by positivity : (0 : ℝ) ≤ (1 + c) ^ 13)
      linarith
    have hX13 : ((1 + ‖a‖) ^ c) ^ 13 ≤
        (1 + ‖a‖) ^ (⌈88 * (5 * β) ^ 6⌉₊ * (1 + c) ^ 13 + 13 * c) := by
      rw [← pow_mul]
      refine pow_le_pow_right₀ hx1' ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _
    have hX12 : ((1 + ‖a‖) ^ c) ^ 12 ≤ ((1 + ‖a‖) ^ c) ^ 13 :=
      pow_le_pow_right₀ hX1 (by norm_num)
    have hc12 : (1 + (c : ℝ)) ^ 12 ≤ (1 + c) ^ 13 := pow_le_pow_right₀ hc1 (by norm_num)
    have hcc : (1 + (c : ℝ)) ^ 12 * c ≤ (1 + c) ^ 13 := by
      calc (1 + (c : ℝ)) ^ 12 * c ≤ (1 + c) ^ 12 * (1 + c) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (1 + c) ^ 13 := by ring
    refine ⟨k1.trans ?_, k2.trans ?_⟩
    · have hL3 := pow_le_pow_right₀ hL1 (show 3 ≤ 6 by norm_num)
      have hL6 := one_le_pow₀ (n := 6) hL1
      calc 5 * (5 * β * (1 + ‖tower ρ a sh k (pairLeft x)‖) ^ 2) ^ 3
          ≤ 5 * (5 * β * ((1 + c) * (1 + ‖a‖) ^ c) ^ 2) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ0 hΛ 3) (by norm_num)
        _ ≤ 88 * (5 * β * ((1 + c) * (1 + ‖a‖) ^ c) ^ 2) ^ 6 := by linarith
        _ = 88 * (5 * β) ^ 6 * (1 + c) ^ 12 * ((1 + ‖a‖) ^ c) ^ 12 := by rw [hL]; ring
        _ ≤ 88 * (5 * β) ^ 6 * (1 + c) ^ 13 * ((1 + ‖a‖) ^ c) ^ 13 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc12 (by positivity)) hX12 (by positivity)
              (by positivity)
        _ ≤ _ := mul_le_mul hA' hX13 (by positivity) (by positivity)
    · calc 88 * (5 * β * (1 + ‖tower ρ a sh k (pairLeft x)‖) ^ 2) ^ 6 *
            ‖tower ρ a sh k (pairLeft x) - tower ρ a sh k (pairLeft x) * tower ρ a sh k (pairLeft x)‖
          ≤ 88 * (5 * β * ((1 + c) * (1 + ‖a‖) ^ c) ^ 2) ^ 6 *
              (c * (1 + ‖a‖) ^ c * ‖a - a * a‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ0 hΛ 6) (by norm_num)) hv2
              (norm_nonneg _) (by positivity)
        _ = 88 * (5 * β) ^ 6 * ((1 + c) ^ 12 * c) * ((1 + ‖a‖) ^ c) ^ 13 * ‖a - a * a‖ := by
            rw [hL]; ring
        _ ≤ 88 * (5 * β) ^ 6 * (1 + c) ^ 13 *
              (1 + ‖a‖) ^ (⌈88 * (5 * β) ^ 6⌉₊ * (1 + c) ^ 13 + 13 * c) * ‖a - a * a‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hcc (by positivity))
              hX13 (by positivity) (by positivity)) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' (by positivity))
              (norm_nonneg _)

end Bost.Graph.Bott
