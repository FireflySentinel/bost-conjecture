module

public import Bost.KK.RealTensor.Basic

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.KK.RealTensor

theorem norm_le_of_action {Q R H C B : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup R]
    [Module ℝ R] [NormedAddCommGroup H] [NormedSpace ℝ H] [NonUnitalNormedRing C] [StarRing C]
    [CStarRing C] [NormedSpace ℝ C] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    (V : P →ₗ[ℝ] H) (m : P →ₗ[ℝ] C) (O : Q ⊗[ℝ] R →ₗ[ℝ] (H →L[ℝ] H))
    (τ : Q ⊗[ℝ] R →ₗ[ℝ] C) (β : C →L[ℝ] B) (hV : ∀ t, ‖V t‖ = ‖m t‖)
    (ha : ∀ s t, ∃ t', O s (V t) = V t' ∧ m t' = τ s * m t)
    (hb : ∀ s, ‖O s‖ ≤ ‖β (τ s)‖) (hm : Dense (Set.range m)) (hτ : DenseRange τ) (x : C) :
    ‖x‖ ≤ ‖β x‖ := by
  have h₁ (s : Q ⊗[ℝ] R) (z : C) : ‖τ s * z‖ ≤ ‖β (τ s)‖ * ‖z‖ := by
    refine (show DenseRange m from hm).induction_on (p := fun z => ‖τ s * z‖ ≤ ‖β (τ s)‖ * ‖z‖)
      z (isClosed_le (continuous_const.mul continuous_id).norm
      (continuous_const.mul continuous_norm)) fun t => ?_
    obtain ⟨t', e, f⟩ := ha s t
    calc ‖τ s * m t‖ = ‖V t'‖ := by rw [hV, f]
      _ = ‖O s (V t)‖ := by rw [e]
      _ ≤ ‖O s‖ * ‖V t‖ := (O s).le_opNorm _
      _ ≤ ‖β (τ s)‖ * ‖m t‖ := by
        rw [hV t]
        exact mul_le_mul_of_nonneg_right (hb s) (norm_nonneg _)
  have h₂ (z : C) : ‖x * z‖ ≤ ‖β x‖ * ‖z‖ :=
    hτ.induction_on (p := fun x => ‖x * z‖ ≤ ‖β x‖ * ‖z‖) x
      (isClosed_le (continuous_id.mul continuous_const).norm
        (β.continuous.norm.mul continuous_const)) fun s => h₁ s z
  have h := h₂ (star x)
  rw [CStarRing.norm_self_mul_star, norm_star] at h
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right h h0

end Bost.KK.RealTensor
