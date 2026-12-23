module

public import Bost.Index.Paths
public import Bost.Index.RemaindersAnalytic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.VectorMeasure Function Set
open scoped NNReal ENNReal

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.LocallyCompact.VectorKernelSampling

def Chain (m : ℕ) (v w : ℤ → ℝ) : Prop :=
  (∀ j : ℤ, (j ≤ 0 ∨ (m : ℤ) < j) → w j = v j) ∧ ∀ i : ℕ, i < m → w i ≤ w ((i + 1 : ℕ) : ℤ)

theorem Chain.update {m : ℕ} {v w : ℤ → ℝ} (h : Chain m v w) {t : ℝ} (ht : w m ≤ t) :
    Chain (m + 1) v (update w ((m + 1 : ℕ) : ℤ) t) := by
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · have hne : j ≠ ((m + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [update_of_ne hne]
    exact h.1 j (by push_cast at hj; omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [update_of_ne (by push_cast; omega), update_of_ne (by push_cast; omega)]
      exact h.2 i hi
    · rw [update_of_ne (by push_cast; omega), update_self]
      exact ht

theorem integral_pow_sub (B a M : ℝ) (k : ℕ) :
    ∫ t in a..B, M / k.factorial * (B - t) ^ k = M * (B - a) ^ (k + 1) / (k + 1).factorial := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x => x ^ k), integral_pow, sub_self,
    zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

section Simplex

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

omit [NormedSpace ℝ A] in
theorem norm_zsmul_neg_one_pow (n : ℕ) (x : A) : ‖((-1 : ℤ) ^ n) • x‖ = ‖x‖ := by
  rcases neg_one_pow_eq_or ℤ n with h | h <;> simp [h]

theorem integral_eq_of_zero_above {H : ℝ → A} {a β B : ℝ} (haβ : a ≤ β) (hβB : β ≤ B)
    (hH : ∀ t, β < t → H t = 0) : ∫ t in a..B, H t = ∫ t in a..β, H t := by
  have he : H = (Iic β).indicator H := by
    funext t
    by_cases ht : t ≤ β
    · rw [indicator_of_mem (show t ∈ Iic β from ht)]
    · rw [indicator_of_notMem (show t ∉ Iic β from ht), hH t (not_le.1 ht)]
  rw [intervalIntegral.integral_of_le (haβ.trans hβB), intervalIntegral.integral_of_le haβ]
  conv_lhs => rw [he]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hβB]

theorem simplexRaw_congr_top {B B' β : ℝ} {v : ℤ → ℝ} (hv : v 0 ≤ β) (hB : β ≤ B)
    (hB' : β ≤ B') (m : ℕ) :
    ∀ F₁ F₂ : (ℤ → ℝ) → Gr A,
      (∀ w, Chain m v w → w m ≤ β → F₁ w = F₂ w) →
      (∀ w, Chain m v w → β < w m → w m ≤ B → F₁ w = 0) →
      (∀ w, Chain m v w → β < w m → w m ≤ B' → F₂ w = 0) →
      simplexRaw B m F₁ v = simplexRaw B' m F₂ v := by
  induction m with
  | zero =>
    intro F₁ F₂ h _ _
    exact h v ⟨fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (by simpa using hv)
  | succ m ih =>
    intro F₁ F₂ h h₁ h₂
    refine ih _ _ (fun w hw hwβ => ?_) (fun w hw hβw hwB => ?_) (fun w hw hβw hwB => ?_)
    · ext J
      let H : ℝ → A := fun t =>
        if t ≤ β then F₂ (update w ((m + 1 : ℕ) : ℤ) t) (insert ((m + 1 : ℕ) : ℤ) J) else 0
      have hH : ∀ t, β < t → H t = 0 := fun t ht => by simp [H, not_le.2 ht]
      have e₁ : (∫ t in w m..B, F₁ (update w ((m + 1 : ℕ) : ℤ) t) (insert ((m + 1 : ℕ) : ℤ) J)) =
          ∫ t in w m..B, H t := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
        rw [uIoc_of_le (hwβ.trans hB)] at ht
        have hc := hw.update (t := t) ht.1.le
        by_cases htβ : t ≤ β
        · simp only [H, htβ, ite_true]
          rw [h _ hc (by rw [update_self]; exact htβ)]
        · simp only [H, htβ, ite_false]
          rw [h₁ _ hc (by rw [update_self]; exact not_le.1 htβ) (by rw [update_self]; exact ht.2)]
          rfl
      have e₂ : (∫ t in w m..B', F₂ (update w ((m + 1 : ℕ) : ℤ) t)
          (insert ((m + 1 : ℕ) : ℤ) J)) = ∫ t in w m..B', H t := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
        rw [uIoc_of_le (hwβ.trans hB')] at ht
        have hc := hw.update (t := t) ht.1.le
        by_cases htβ : t ≤ β
        · simp only [H, htβ, ite_true]
        · simp only [H, htβ, ite_false]
          rw [h₂ _ hc (by rw [update_self]; exact not_le.1 htβ) (by rw [update_self]; exact ht.2)]
          rfl
      show (∫ t in w m..B, F₁ (update w ((m + 1 : ℕ) : ℤ) t) (insert ((m + 1 : ℕ) : ℤ) J)) =
        ∫ t in w m..B', F₂ (update w ((m + 1 : ℕ) : ℤ) t) (insert ((m + 1 : ℕ) : ℤ) J)
      rw [e₁, e₂, integral_eq_of_zero_above hwβ hB hH, integral_eq_of_zero_above hwβ hB' hH]
    · ext J
      simp only [Gr.zero_apply]
      refine (intervalIntegral.integral_congr_ae (g := fun _ => (0 : A))
        (ae_of_all _ fun t ht => ?_)).trans intervalIntegral.integral_zero
      rw [uIoc_of_le hwB] at ht
      have hc := hw.update (t := t) ht.1.le
      rw [h₁ _ hc (by rw [update_self]; linarith [ht.1]) (by rw [update_self]; exact ht.2)]
      rfl
    · ext J
      simp only [Gr.zero_apply]
      refine (intervalIntegral.integral_congr_ae (g := fun _ => (0 : A))
        (ae_of_all _ fun t ht => ?_)).trans intervalIntegral.integral_zero
      rw [uIoc_of_le hwB] at ht
      have hc := hw.update (t := t) ht.1.le
      rw [h₂ _ hc (by rw [update_self]; linarith [ht.1]) (by rw [update_self]; exact ht.2)]
      rfl

theorem simplex_congr_top {B B' β : ℝ} {v : ℤ → ℝ} (hv : v 0 ≤ β) (hB : β ≤ B)
    (hB' : β ≤ B') (m : ℕ) {F : (ℤ → ℝ) → Gr A}
    (hF : ∀ w, Chain m v w → β < w m → F w = 0) : simplex B m F v = simplex B' m F v := by
  unfold simplex
  rw [simplexRaw_congr_top hv hB hB' m F F (fun _ _ _ => rfl) (fun w hw h _ => hF w hw h)
    (fun w hw h _ => hF w hw h)]

end Simplex

section Operators

variable {G : Type*} [Group G] {X Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟]

theorem Increments.vint_norm_le (W : Increments G Gh 𝒟) {n : ℕ} {F : (Fin n → Gh) → Gr 𝒟}
    {M : ℝ} (hM : 0 ≤ M) (I : Finset ℤ) (hF : ∀ g, ‖F g I‖ ≤ M) :
    ‖W.vint F I‖ ≤ M * (W.P n).variation.real univ := by
  have h := VectorMeasure.norm_integral_le_of_norm_le_const (μ := W.P n) (B := rowMul)
    (f := fun g => F g I) (ae_of_all _ hF)
  refine h.trans ?_
  have hv : 0 ≤ (W.P n).variation.real univ := measureReal_nonneg
  calc M * ‖(rowMul : 𝒟 →L[ℝ] 𝒟 →L[ℝ] 𝒟)‖ * (W.P n).variation.real univ ≤
        M * 1 * (W.P n).variation.real univ := by gcongr; exact norm_rowMul_le
    _ = _ := by rw [mul_one]

namespace Setting

variable (S : Setting G X Gh 𝒟)

theorem T_congr_top (m : ℕ) {B B' β : ℝ} (hβ : 0 ≤ β) (hB : β ≤ B) (hB' : β ≤ B')
    (a : Form X ℝ) (f : Form X 𝒟) (b : ℤ → X) (v : ℤ → ℝ)
    (h : ∀ g w, Chain m v w → v 0 + β < w m → S.integrand m a f b g w = 0) :
    S.T m B a f b v = S.T m B' a f b v := by
  unfold T
  congr 1
  funext g
  exact simplex_congr_top (by linarith) (by linarith) (by linarith) m (h g)

end Setting

end Operators

end Bost.Index
