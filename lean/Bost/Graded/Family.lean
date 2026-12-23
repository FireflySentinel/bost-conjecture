module

public import Bost.An.Complete
public import Bost.Graded.Moment

@[expose] public section

noncomputable section

open scoped ENNReal Matrix.Norms.Operator unitInterval

namespace Bost

variable {G A ι : Type} [Group G] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [Fintype ι] [DecidableEq ι] {Z : Type*} [TopologicalSpace Z]

structure CrossedFamilyTransfer (α : IsometricAction ℝ G A) {L : WordLen G}
    {a M ε : ℝ} {N K : ℕ} (T : TransferData L a M N K ε)
    (p : Z → Matrix ι ι (CrossedProduct α)) : Prop where
  continuous_approx : Continuous fun v : I × Z => T.crossedEval α v.1 (p v.2)
  continuous_homotopy : Continuous fun v : I × Z => T.crossedFix α v.1 (p v.2)
  idempotent : ∀ s x, T.crossedFix α s (p x) * T.crossedFix α s (p x) = T.crossedFix α s (p x)
  bounds : ∀ s x, ‖T.crossedEval α s (p x)‖ ≤ T.Λ ∧
    ‖T.crossedEval α s (p x) * T.crossedEval α s (p x) - T.crossedEval α s (p x)‖ ≤ (T.Λ ^ K)⁻¹
  close : ∀ s x, ‖T.crossedFix α s (p x) - T.crossedEval α s (p x)‖ ≤
    (2 * T.Λ + 1) * (2 * (T.Λ ^ K)⁻¹)
  start : ∀ x (i j : T.S × ι), T.crossedFix α 0 (p x) i j =
    open Classical in
    if i.1 = j.1 then
      if i.1 = T.pt then p x i.2 j.2 else
        if T.ref i.1 then (1 : Matrix ι ι (CrossedProduct α)) i.2 j.2 else 0
    else 0
  terminal_propagation : ∀ x (i j : T.S × ι) g,
    T.crossedEval α 1 (p x) i j g ≠ 0 → dist1 (T.z i.1) (g • T.z j.1) ≤ ε
  relative : ∀ {X : Type} [MulAction G X] (x : Z) (y : ι → X),
    (∀ i j g, p x i j g ≠ 0 → y i = g • y j) →
    ∀ s (i j : T.S × ι) g, T.crossedFix α s (p x) i j g ≠ 0 → y i.2 = g • y j.2

namespace TransferData

variable {L : WordLen G} {a M ε : ℝ} {N K : ℕ} (T : TransferData L a M N K ε)
  (α : IsometricAction ℝ G A) {p : Z → Matrix ι ι (CrossedProduct α)}

private theorem inverse_pow_le (hK : 3 ≤ K) : (T.Λ ^ K)⁻¹ ≤ (8 : ℝ)⁻¹ := by
  have h : (8 : ℝ) ≤ T.Λ ^ K :=
    calc 8 = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hK
      _ ≤ T.Λ ^ K := pow_le_pow_left₀ (by norm_num) T.two_le K
  exact inv_anti₀ (by norm_num) h

theorem crossedFamily (hK : 3 ≤ K) (h1 : ‖(1 : A)‖ ≤ 1)
    (hp : ∀ x, p x * p x = p x)
    (hm : ∀ x, ∑' g, ‖(p x).map (fun y => y g)‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M)
    (hc : Continuous fun v : I × Z => T.crossedEval α v.1 (p v.2)) :
    CrossedFamilyTransfer α T p := by
  have hK' : 4 * (T.Λ ^ K)⁻¹ < 1 := by
    linarith [T.inverse_pow_le hK, show (8 : ℝ)⁻¹ = 1 / 8 by norm_num]
  have hs s x := T.crossedEval_small α h1 s (p x) (hp x) (hm x) hK'
  have hb s x := T.crossedEval_bounds α h1 s (p x) (hp x) (hm x)
  refine ⟨hc, continuous_idemFix_comp hc (fun v => hs v.1 v.2),
    fun s x => T.crossedFix_idempotent α s (p x) (hs s x), hb, ?_, ?_, ?_, ?_⟩
  · intro s x
    have he := (hb s x).2
    rw [← norm_sub_rev] at he
    have ht : 8 * ‖T.crossedEval α s (p x) - T.crossedEval α s (p x) *
        T.crossedEval α s (p x)‖ ≤ 1 := by
      linarith [he.trans (T.inverse_pow_le hK), show (8 : ℝ)⁻¹ = 1 / 8 by norm_num]
    refine (norm_idemFix_sub_le' ht).trans ?_
    exact mul_le_mul (by linarith [(hb s x).1]) (by linarith [he]) (by positivity)
      (by linarith [T.two_le])
  · intro x i j
    rw [T.crossedFix_start α (p x) (hp x)]
    exact T.crossedEval_start α (p x) i j
  · intro x i j g
    exact T.crossedEval_prop α (p x) i j g
  · intro X _ x y hy s i j g
    exact T.crossedFix_ctrl α s (p x) hy (hs s x) i j g

theorem crossedFamily_of_majorant (hK : 3 ≤ K) (h1 : ‖(1 : A)‖ ≤ 1)
    (hp : Continuous p) (hi : ∀ x, p x * p x = p x) {b : G → ℝ≥0∞}
    (hb : ∑' g, b g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M)
    (hd : ∀ x g, ‖(p x).map (fun y => y g)‖ₑ ≤ b g) :
    CrossedFamilyTransfer α T p := by
  exact T.crossedFamily α hK h1 hi
    (fun x => (ENNReal.tsum_le_tsum fun g => mul_le_mul_left (hd x g) _).trans hb)
    (T.continuous_crossedEval α continuous_fst (hp.comp continuous_snd) h1 hb fun v => hd v.2)

end TransferData

namespace CrossedFamilyTransfer

variable {L : WordLen G} {a M ε : ℝ} {N K : ℕ}
  {T : TransferData L a M N K ε} {α : IsometricAction ℝ G A}
  {p : Z → Matrix ι ι (CrossedProduct α)}

theorem continuous_relative (h : CrossedFamilyTransfer α T p)
    {W : Type*} [TopologicalSpace W] (f : W → Z) (y : W → ι → EFin G)
    (hy : ∀ i, Continuous fun w => y w i)
    (hctrl : ∀ w i j g, p (f w) i j g ≠ 0 → y w i = g • y w j) :
    (∀ i : T.S × ι, Continuous fun w => y w i.2) ∧
    ∀ s w (i j : T.S × ι) g, T.crossedFix α s (p (f w)) i j g ≠ 0 →
      y w i.2 = g • y w j.2 :=
  ⟨fun i => hy i.2, fun s w => h.relative (f w) (y w) (hctrl w) s⟩

end CrossedFamilyTransfer

namespace An

theorem crossedFamily_of_majorant (L : WordLen G) {a M : ℝ} (ha : 0 < a)
    (α : IsometricAction ℝ G A) (h1 : ‖(1 : A)‖ ≤ 1) {p : Z → Matrix ι ι (CrossedProduct α)}
    (hp : Continuous p) (hi : ∀ x, p x * p x = p x) {b : G → ℝ≥0∞}
    (hb : ∑' g, b g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M)
    (hd : ∀ x g, ‖(p x).map (fun y => y g)‖ₑ ≤ b g) :
    ∃ N : ℕ, ∀ (K : ℕ) (ε : ℝ), 3 ≤ K → 0 < ε →
      ∃ T : TransferData L a M N K ε, CrossedFamilyTransfer α T p := by
  obtain ⟨N, hN⟩ := transfer G L a M ha
  refine ⟨N, fun K ε hK hε => ?_⟩
  obtain ⟨T⟩ := hN K ε hε
  exact ⟨T, T.crossedFamily_of_majorant α hK h1 hp hi hb hd⟩

theorem crossedFamily_of_uniform_moment (L : WordLen G) {a M : ℝ} (ha : 0 < a)
    (α : IsometricAction ℝ G A) (h1 : ‖(1 : A)‖ ≤ 1) {p : Z → Matrix ι ι (CrossedProduct α)}
    (hp : Continuous p) (hi : ∀ x, p x * p x = p x)
    (hm : ∀ x, ∑' g, ‖(p x).map (fun y => y g)‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M) :
    ∃ N : ℕ, ∀ (K : ℕ) (ε : ℝ), 3 ≤ K → 0 < ε →
      ∃ T : TransferData L (a / 2) (2 * max M 0 + 1) N K ε, CrossedFamilyTransfer α T p := by
  let M₀ := max M 0
  have hM : 0 ≤ M₀ := le_max_right _ _
  have hm₀ x := (hm x).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0))
  have hba : a / 2 < a := by linarith
  obtain ⟨N, hN⟩ := transfer G L (a / 2) (2 * M₀ + 1) (by positivity)
  refine ⟨N, fun K ε hK hε => ?_⟩
  obtain ⟨T⟩ := hN K ε hε
  have hb x : ∑' g, ‖(p x).map (fun y => y g)‖ₑ * ENNReal.ofReal (L.weight (a / 2) g) ≤
      ENNReal.ofReal (2 * M₀ + 1) :=
    ((ENNReal.tsum_le_tsum fun g =>
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (L.weight_mono hba.le g)) _).trans (hm₀ x)).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  exact ⟨T, T.crossedFamily α hK h1 hi hb
    (T.continuous_crossedEval_of_uniform_moment α hM h1 hba continuous_fst
      (hp.comp continuous_snd) (fun v => hm₀ v.2))⟩

private theorem half_weight_le_exponential (L : WordLen G) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, L.weight (a / 2) g ≤ C * Real.exp (a * L.len g) := by
  let c : ℝ := min 1 (a / 4)
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  refine ⟨(c ^ 2)⁻¹, by positivity, fun g => ?_⟩
  let d : ℝ := L.len g
  have hd : 0 ≤ d := by positivity
  have h₀ : c ≤ 1 := min_le_left _ _
  have h₁ : c * d ≤ a / 4 * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd
  have h₂ : c * (1 + d) ≤ Real.exp (a / 4 * d) :=
    (show c * (1 + d) ≤ a / 4 * d + 1 by linarith [h₀, h₁]).trans (Real.add_one_le_exp _)
  have h₃ := pow_le_pow_left₀ (show 0 ≤ c * (1 + d) by positivity) h₂ 2
  have he : (Real.exp (a / 4 * d)) ^ 2 = Real.exp (a / 2 * d) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, he] at h₃
  have h₄ : (1 + d) ^ 2 ≤ (c ^ 2)⁻¹ * Real.exp (a / 2 * d) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    exact h₃
  change Real.exp (a / 2 * d) * (1 + d) ^ 2 ≤ (c ^ 2)⁻¹ * Real.exp (a * d)
  calc _ ≤ Real.exp (a / 2 * d) * ((c ^ 2)⁻¹ * Real.exp (a / 2 * d)) :=
      mul_le_mul_of_nonneg_left h₄ (Real.exp_pos _).le
    _ = (c ^ 2)⁻¹ * (Real.exp (a / 2 * d) * Real.exp (a / 2 * d)) := by ac_rfl
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

theorem crossedFamily_of_exponentialMoment (L : WordLen G) {a M : ℝ} (ha : 0 < a)
    (α : IsometricAction ℝ G A) (h1 : ‖(1 : A)‖ ≤ 1) {p : Z → Matrix ι ι (CrossedProduct α)}
    (hp : Continuous p) (hi : ∀ x, p x * p x = p x)
    (hm : ∀ x, ∑' g, ‖(p x).map (fun y => y g)‖ₑ * ENNReal.ofReal (Real.exp (a * L.len g)) ≤
      ENNReal.ofReal M) :
    ∃ (B : ℝ) (N : ℕ), ∀ (K : ℕ) (ε : ℝ), 3 ≤ K → 0 < ε →
      ∃ T : TransferData L (a / 2 / 2) B N K ε, CrossedFamilyTransfer α T p := by
  obtain ⟨C, hC, hw⟩ := half_weight_le_exponential L ha
  let M₀ := max M 0
  have hb x : ∑' g, ‖(p x).map (fun y => y g)‖ₑ * ENNReal.ofReal (L.weight (a / 2) g) ≤
      ENNReal.ofReal (C * M₀) := by
    calc _ ≤ ∑' g, ENNReal.ofReal C *
        (‖(p x).map (fun y => y g)‖ₑ * ENNReal.ofReal (Real.exp (a * L.len g))) := by
          refine ENNReal.tsum_le_tsum fun g => ?_
          have h := ENNReal.ofReal_le_ofReal (hw g)
          rw [ENNReal.ofReal_mul hC] at h
          exact (mul_le_mul_right h _).trans_eq (by ac_rfl)
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hC]
        exact mul_le_mul_right ((hm x).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
  obtain ⟨N, hN⟩ := crossedFamily_of_uniform_moment L (a := a / 2) (by positivity) α h1 hp hi hb
  exact ⟨2 * max (C * M₀) 0 + 1, N, hN⟩

end An
end Bost
