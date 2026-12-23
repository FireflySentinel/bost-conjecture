module

public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap

namespace Bost.KK.Bott11.Osc

theorem positive_of_resolvent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P Q R : H →L[ℝ] H) (r : ℝ) (hr : 0 ≤ r)
    (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (hR : IsSelfAdjoint R)
    (hsq : r • (Q * Q) + R * R = Q)
    (h₁ : ∀ x, -4 * ‖Q x‖ ^ 2 ≤ 2 * ⟪R x, P (Q x)⟫_ℝ)
    (h₂ : ∀ x, -4 * ‖R x‖ ^ 2 ≤ 2 * ⟪x - r • Q x, P (R x)⟫_ℝ) :
    (P * R + R * P + (4 : ℝ) • Q).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  have sP := isSelfAdjoint_iff_isSymmetric.mp hP
  have sQ := isSelfAdjoint_iff_isSymmetric.mp hQ
  have sR := isSelfAdjoint_iff_isSymmetric.mp hR
  have apply_P (x y : H) : ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := sP x y
  have apply_Q (x y : H) : ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ := sQ x y
  have apply_R (x y : H) : ⟪R x, y⟫_ℝ = ⟪x, R y⟫_ℝ := sR x y
  refine ⟨?_, fun x => ?_⟩
  · rw [isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪P (R x) + R (P x) + (4 : ℝ) • Q x, y⟫_ℝ = ⟪x, P (R y) + R (P y) + (4 : ℝ) • Q y⟫_ℝ
    rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, apply_P, apply_R, apply_R (P x), apply_P x, apply_Q]
    ring
  · change 0 ≤ ⟪P (R x) + R (P x) + (4 : ℝ) • Q x, x⟫_ℝ
    have hn : r * ‖Q x‖ ^ 2 + ‖R x‖ ^ 2 = ⟪x, Q x⟫_ℝ := by
      have h := congrArg (fun T : H →L[ℝ] H => ⟪x, T x⟫_ℝ) hsq
      change ⟪x, r • Q (Q x) + R (R x)⟫_ℝ = ⟪x, Q x⟫_ℝ at h
      rwa [inner_add_right, real_inner_smul_right, ← apply_Q, ← apply_R,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    have e : ⟪P (R x) + R (P x) + (4 : ℝ) • Q x, x⟫_ℝ =
        2 * ⟪x, P (R x)⟫_ℝ + 4 * ⟪x, Q x⟫_ℝ := by
      rw [inner_add_left, inner_add_left, real_inner_smul_left, apply_R (P x), apply_P x,
        real_inner_comm x (P (R x)), real_inner_comm x (Q x)]
      ring
    have h1 := h₁ x
    have h2 := h₂ x
    have e1 : ⟪R x, P (Q x)⟫_ℝ = ⟪Q x, P (R x)⟫_ℝ := by
      rw [← apply_P, real_inner_comm]
    rw [e1] at h1
    rw [inner_sub_left, real_inner_smul_left] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hr
    rw [e, ← hn]
    linarith

end Bost.KK.Bott11.Osc
