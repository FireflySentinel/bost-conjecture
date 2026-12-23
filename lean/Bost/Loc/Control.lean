module

public import Bost.Loc.Stage

@[expose] public section

open scoped Matrix.Norms.Operator unitInterval
noncomputable section
namespace Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {C B δ e : ℝ}
    {X : Type*} [TopologicalSpace X] [MulAction G X]
    {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]

structure Control (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (m r : ℕ) (C B δ e : ℝ) : Prop where
  uniform : Uniform 𝕜 C
  large : 32 ≤ B
  bound : C ≤ B
  nonneg : 0 ≤ δ
  small : (B ^ (30^r))^3 * δ ≤ 1
  pos : 0 ≤ e
  prop : 9^r * e ≤ winW m / 64

namespace Control

variable {r : ℕ} (h : Control 𝕜 m r C B δ e)
include h in
theorem small' : B^3 * δ ≤ 1 := by
  have h1 : 1 ≤ B := by linarith [h.large]
  have hb : B ≤ B ^ (30^r) := le_self_pow₀ h1 (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_right (by gcongr : B^3 ≤ (B^(30^r))^3) h.nonneg) h.small

include h in
theorem eight : 8 * δ ≤ 1 :=
  (mul_le_mul_of_nonneg_right (show 8 ≤ B^3 by
    have h1 : 1 ≤ B := by linarith [h.large]
    exact le_trans (by linarith [h.large] : (8 : ℝ) ≤ B) (le_self_pow₀ h1 (by decide))) h.nonneg).trans h.small'

include h in
theorem one : δ ≤ 1 := by linarith [h.eight, h.nonneg]

include h in
theorem smallProp : e ≤ winW m / 8 := by
  have h9 : (1 : ℝ) ≤ 9 ^ r := one_le_pow₀ (by norm_num)
  linarith [h.prop, le_mul_of_one_le_left h.pos h9, winW_pos m]

variable (u : Control 𝕜 m (r+1) C B δ e)

include u in
theorem step : Control 𝕜 m r C (B^30) δ (9*e) := by
  have h1 : 1 ≤ B := by linarith [u.large]
  have hb : B ≤ B ^ 30 := le_self_pow₀ h1 (by decide)
  refine ⟨u.uniform, u.large.trans hb, u.bound.trans hb, u.nonneg, ?_,
    mul_nonneg (by norm_num) u.pos, ?_⟩
  · rw [← pow_mul B 30, ← pow_succ']; exact u.small
  · rw [← mul_assoc, ← pow_succ]; exact u.prop

include u in
theorem window : shift m * (9*e) ≤ 1/2 := by
  have h9 : (1 : ℝ) ≤ 9 ^ r := one_le_pow₀ (by norm_num)
  have hp := (le_mul_of_one_le_left u.step.pos h9).trans u.step.prop
  unfold shift
  rw [div_mul_eq_mul_div, div_le_iff₀ (winW_pos m)]
  linarith

end Control

theorem choose_control (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (m r : ℕ) :
    ∃ (K : ℕ) (ε : ℝ), 0 < ε ∧ ∀ Λ : ℝ, 2 ≤ Λ →
      ∃ C B, 32*Λ ≤ B ∧ Control 𝕜 m r C B ((Λ^K)⁻¹) ε := by
  obtain ⟨C,hC⟩ := exists_uniform 𝕜
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (max 32 C) (by norm_num : (1:ℝ) < 2)
  have hw := winW_pos m
  refine ⟨(p+1) * (30^r) * 3, winW m / 64 / 9^r, by positivity, ?_⟩
  intro Λ hΛ
  have hc := hp.le.trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hΛ p)
  have h1 := (le_max_left _ _).trans hc
  have h2 := (le_max_right _ _).trans hc
  have h3 : Λ^p ≤ Λ^(p+1) := pow_le_pow_right₀ (by linarith) (by omega)
  refine ⟨C,Λ^(p+1), by rw [pow_succ]; gcongr,
    hC, h1.trans h3, h2.trans h3, by positivity, ?_, by positivity, ?_⟩
  · rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc, mul_inv_cancel₀ (by positivity)]
  · rw [mul_div_cancel₀ _ (by positivity)]

end Bost.Loc
