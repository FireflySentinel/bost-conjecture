module

public import Bost.Graph.Bott.Props

public section

noncomputable section
open scoped Classical Matrix.Norms.Operator
open Matrix

namespace Bost.Graph.Bott

def defectInd {κ : Type*} (p : κ → Prop) (i : κ) : ℝ := if p i then 1 else 0

theorem defectInd_nonneg {κ : Type*} (p : κ → Prop) (i : κ) : 0 ≤ defectInd p i := by
  unfold defectInd; split_ifs <;> norm_num

theorem defectInd_le_one {κ : Type*} (p : κ → Prop) (i : κ) : defectInd p i ≤ 1 := by
  unfold defectInd; split_ifs <;> norm_num

theorem defect_clutch_sub {S : Type*} [Ring S] (a a' : S) :
    clutch a a' - !![1, 0; 0, 0] =
      !![-((a * a' - 1) * (a * a' - 1)), -((1 - (a * a' - 1)) * a * (a' * a - 1));
        -((a' * a - 1) * a'), (a' * a - 1) * (a' * a - 1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clutch, wMat, wInv] <;> noncomm_ring

theorem defect_entries {S : Type*} (x00 x01 x10 x11 : S) (Φ : S → Prop)
    (h00 : Φ x00) (h01 : Φ x01) (h10 : Φ x10) (h11 : Φ x11) (a b : Fin 2) :
    Φ (!![x00, x01; x10, x11] a b) := by
  fin_cases a <;> fin_cases b
  · exact h00
  · exact h01
  · exact h10
  · exact h11

theorem defect_sandwich {S : Type*} [NormedRing S] {h P X : S} (h1 : (1 - h) * P = 1 - h)
    (h2 : P * (1 - h) = 1 - h) (hh : ‖h‖ ≤ 1) (hh' : ‖1 - h‖ ≤ 1) :
    ‖h * X * h - X‖ ≤ ‖P * X‖ + ‖X * P‖ := by
  have e : h * X * h - X = -((1 - h) * (P * X)) - h * (X * P) * (1 - h) := by
    calc h * X * h - X = -((1 - h) * X) - h * X * (1 - h) := by noncomm_ring
      _ = -(((1 - h) * P) * X) - h * X * (P * (1 - h)) := by rw [h1, h2]
      _ = -((1 - h) * (P * X)) - h * (X * P) * (1 - h) := by simp only [mul_assoc]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  have a1 : ‖(1 - h) * (P * X)‖ ≤ ‖P * X‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hh')
  have a2 : ‖h * (X * P) * (1 - h)‖ ≤ ‖X * P‖ := by
    refine norm_mul₃_le.trans ?_
    have := mul_le_mul (mul_le_mul_of_nonneg_right hh (norm_nonneg (X * P))) hh' (norm_nonneg _)
      (by positivity)
    linarith
  linarith

section Defect

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

theorem defect_norm_skron_le {κ γ : Type*} [Fintype κ] [Fintype γ] (p : Matrix κ κ R)
    (e : Matrix γ γ ℂ) : ‖skron p e‖ ≤ ‖e‖ * ‖p‖ := by
  refine Ell1.matrix_norm_le (by positivity) fun x => ?_
  calc ∑ y, ‖skron p e x y‖ = (∑ j, ‖p x.1 j‖) * ∑ b, ‖e x.2 b‖ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
        rw [skron_apply, norm_smul, mul_comm]
    _ ≤ ‖p‖ * ‖e‖ := mul_le_mul (Ell1.matrix_row_sum_le p x.1) (Ell1.matrix_row_sum_le e x.2)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
    _ = ‖e‖ * ‖p‖ := mul_comm _ _

omit [NormedAlgebra ℂ R] in
theorem defect_norm_flat_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin 2) (Fin 2) (Matrix (κ × Fin cdim) (κ × Fin cdim) R)) :
    ‖(flat X : Matrix (κ × BI ℂ) (κ × BI ℂ) R)‖ ≤ ∑ a, ∑ b, ‖X a b‖ := by
  refine Ell1.matrix_norm_le (by positivity) fun x => ?_
  obtain ⟨i, a, c⟩ := x
  have h1 : ∑ y, ‖(flat X : Matrix (κ × BI ℂ) (κ × BI ℂ) R) (i, a, c) y‖ =
      ∑ w : Fin 2 × (κ × Fin cdim), ‖X a w.1 (i, c) w.2‖ :=
    ((blockEquiv κ).sum_comp fun y => ‖(flat X : Matrix (κ × BI ℂ) (κ × BI ℂ) R) (i, a, c) y‖).symm
  rw [h1, Fintype.sum_prod_type]
  calc ∑ b, ∑ z, ‖X a b (i, c) z‖ ≤ ∑ b, ‖X a b‖ :=
        Finset.sum_le_sum fun b _ => Ell1.matrix_row_sum_le (X a b) (i, c)
    _ ≤ ∑ a, ∑ b, ‖X a b‖ :=
        Finset.single_le_sum (f := fun a => ∑ b, ‖X a b‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)

theorem defect_flat_diag {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → ℝ) :
    (flat (diagonal fun _ => (diagR fun x : κ × Fin cdim => f x.1 :
      Matrix (κ × Fin cdim) (κ × Fin cdim) R)) : Matrix (κ × BI ℂ) (κ × BI ℂ) R) =
      diagR fun x : κ × BI ℂ => f x.1 := by
  ext ⟨i, a, c⟩ ⟨j, b, d⟩
  change (diagonal fun _ => (diagR fun x : κ × Fin cdim => f x.1 :
      Matrix (κ × Fin cdim) (κ × Fin cdim) R)) a b (i, c) (j, d) =
    (diagR fun x : κ × BI ℂ => f x.1 : Matrix (κ × BI ℂ) (κ × BI ℂ) R) (i, a, c) (j, b, d)
  by_cases ha : a = b
  · subst ha
    simp [diagR, diagonal_apply]
  · simp [diagR, ha]

theorem defect_baseE {κ : Type*} [Fintype κ] [DecidableEq κ] :
    (baseE : Matrix (κ × BI ℂ) (κ × BI ℂ) R) =
      flat (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (Matrix (κ × Fin cdim) (κ × Fin cdim) R)) := by
  ext ⟨i, a, c⟩ ⟨j, b, d⟩
  change (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (Matrix (Fin cdim) (Fin cdim) ℂ)) a b c d •
      (1 : Matrix κ κ R) i j =
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (Matrix (κ × Fin cdim) (κ × Fin cdim) R)) a b
      (i, c) (j, d)
  fin_cases a <;> fin_cases b <;> by_cases hi : i = j <;> by_cases hc : c = d <;>
    simp [one_apply, hi, hc]

theorem defect_diagR_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (f g : κ → ℝ) :
    (diagR f : Matrix κ κ R) * diagR g = diagR fun i => f i * g i := by
  simp only [diagR, diagonal_mul_diagonal, Complex.ofReal_mul, map_mul]

theorem defect_one_sub_diagR {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → ℝ) :
    (1 : Matrix κ κ R) - diagR f = diagR fun i => 1 - f i := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [diagR]
  · simp [diagR, one_apply_ne h, diagonal_apply_ne _ h]

theorem defect_diagR_skron {κ γ : Type*} [Fintype κ] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    (f : κ → ℝ) (N : Matrix κ κ R) (e : Matrix γ γ ℂ) :
    (diagR (fun x : κ × γ => f x.1) : Matrix (κ × γ) (κ × γ) R) * skron N e =
      skron (diagR f * N) e := by
  ext ⟨i, b⟩ ⟨j, b'⟩
  simp only [diagR, diagonal_mul, skron_apply, mul_smul_comm]

theorem defect_skron_diagR {κ γ : Type*} [Fintype κ] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    (f : κ → ℝ) (N : Matrix κ κ R) (e : Matrix γ γ ℂ) :
    skron N e * (diagR (fun x : κ × γ => f x.1) : Matrix (κ × γ) (κ × γ) R) =
      skron (N * diagR f) e := by
  ext ⟨i, b⟩ ⟨j, b'⟩
  simp only [diagR, mul_diagonal, skron_apply, smul_mul_assoc]

theorem defect_skron_add_right {κ γ : Type*} (p : Matrix κ κ R) (e e' : Matrix γ γ ℂ) :
    skron p (e + e') = skron p e + skron p e' := by
  ext x y
  simp [skron_apply, add_smul]

theorem defect_skron_neg_right {κ γ : Type*} (p : Matrix κ κ R) (e : Matrix γ γ ℂ) :
    skron p (-e) = -skron p e := by
  ext x y
  simp [skron_apply]

theorem defect_UV {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ R)
    {Y Y' : Matrix (Fin cdim) (Fin cdim) ℂ} (h : Y * Y' = 1) :
    (1 + skron M (Y - 1)) * (1 + skron M (Y' - 1)) - 1 =
      skron (M - M * M) ((Y - 1) + (Y' - 1)) := by
  have hZ : (Y - 1) * (Y' - 1) = -((Y - 1) + (Y' - 1)) := by
    have e : (Y - 1) * (Y' - 1) = Y * Y' - Y - Y' + 1 := by noncomm_ring
    rw [e, h]
    abel
  calc (1 + skron M (Y - 1)) * (1 + skron M (Y' - 1)) - 1
      = skron M (Y - 1) + skron M (Y' - 1) + skron M (Y - 1) * skron M (Y' - 1) := by
        noncomm_ring
    _ = skron (M - M * M) ((Y - 1) + (Y' - 1)) := by
        rw [skron_mul, hZ, defect_skron_neg_right, skron_sub, ← defect_skron_add_right]
        abel

theorem defect_HP {κ γ : Type*} [Fintype κ] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    (H : κ → ℝ) (p : κ → Prop) (hHp : ∀ i, H i ≠ 1 → p i) :
    (1 - diagR (fun x : κ × γ => H x.1) : Matrix (κ × γ) (κ × γ) R) *
        diagR (fun x : κ × γ => defectInd p x.1) = 1 - diagR (fun x : κ × γ => H x.1) ∧
      (diagR (fun x : κ × γ => defectInd p x.1) : Matrix (κ × γ) (κ × γ) R) *
        (1 - diagR (fun x : κ × γ => H x.1)) = 1 - diagR (fun x : κ × γ => H x.1) := by
  have h : ∀ x : κ × γ, (1 - H x.1) * defectInd p x.1 = 1 - H x.1 := by
    intro x
    by_cases hp : p x.1
    · simp [defectInd, hp]
    · have : H x.1 = 1 := by
        by_contra h
        exact hp (hHp _ h)
      simp [this]
  rw [defect_one_sub_diagR, defect_diagR_mul, defect_diagR_mul]
  constructor
  · congr 1
    ext x
    exact h x
  · congr 1
    ext x
    rw [mul_comm]
    exact h x

section Loc

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (v : Matrix κ κ R) (D : κ → ℝ) (p : κ → Prop)

theorem defect_left
    (hloc : ∀ i, p i → (D i = 0 ∧ ∀ j, (v i j ≠ 0 ∨ v j i ≠ 0) → D j = 0) ∨
      (D i = 1 ∧ ∀ j, (v i j ≠ 0 ∨ v j i ≠ 0) → D j = 1)) :
    (diagR (defectInd p) : Matrix κ κ R) * (diagR D * v - diagR D * v * (diagR D * v)) =
      diagR (defectInd fun i => p i ∧ D i = 1) * (v - v * v) := by
  have h1 : (diagR (defectInd p) : Matrix κ κ R) * diagR D =
      diagR (defectInd fun i => p i ∧ D i = 1) := by
    rw [defect_diagR_mul]
    congr 1
    ext i
    by_cases hp : p i
    · rcases hloc i hp with ⟨h0, -⟩ | ⟨h0, -⟩ <;> simp [defectInd, hp, h0]
    · simp [defectInd, hp]
  have h2 : (diagR (defectInd fun i => p i ∧ D i = 1) : Matrix κ κ R) * v * diagR D =
      diagR (defectInd fun i => p i ∧ D i = 1) * v := by
    ext i j
    simp only [diagR, mul_diagonal, diagonal_mul]
    by_cases hg : p i ∧ D i = 1
    · by_cases hv : v i j = 0
      · simp [hv]
      · have hDj : D j = 1 := by
          rcases hloc i hg.1 with ⟨h0, -⟩ | ⟨-, hj⟩
          · linarith [hg.2]
          · exact hj j (Or.inl hv)
        simp [hDj]
    · simp [defectInd, hg]
  calc (diagR (defectInd p) : Matrix κ κ R) * (diagR D * v - diagR D * v * (diagR D * v))
      = (diagR (defectInd p) * diagR D) * v -
          ((diagR (defectInd p) * diagR D) * v * diagR D) * v := by
        simp only [mul_sub, mul_assoc]
    _ = _ := by rw [h1, h2, mul_sub, mul_assoc]

theorem defect_right
    (hloc : ∀ i, p i → (D i = 0 ∧ ∀ j, (v i j ≠ 0 ∨ v j i ≠ 0) → D j = 0) ∨
      (D i = 1 ∧ ∀ j, (v i j ≠ 0 ∨ v j i ≠ 0) → D j = 1)) :
    (diagR D * v - diagR D * v * (diagR D * v)) * (diagR (defectInd p) : Matrix κ κ R) =
      diagR D * (v - v * v) * diagR (defectInd fun i => p i ∧ D i = 1) := by
  have h1 : diagR D * v * (diagR (defectInd p) : Matrix κ κ R) =
      diagR D * v * diagR (defectInd fun i => p i ∧ D i = 1) := by
    ext i j
    simp only [diagR, mul_diagonal, diagonal_mul]
    by_cases hp : p j
    · rcases hloc j hp with ⟨-, hj⟩ | ⟨h0, -⟩
      · by_cases hv : v i j = 0
        · simp [hv]
        · have hDi := hj i (Or.inr hv)
          simp [defectInd, hp, hDi]
      · simp [defectInd, hp, h0]
    · simp [defectInd, hp]
  have h2 : (diagR D : Matrix κ κ R) * v * diagR (defectInd fun i => p i ∧ D i = 1) =
      v * diagR (defectInd fun i => p i ∧ D i = 1) := by
    ext i j
    simp only [diagR, mul_diagonal, diagonal_mul]
    by_cases hg : p j ∧ D j = 1
    · by_cases hv : v i j = 0
      · simp [hv]
      · have hDi : D i = 1 := by
          rcases hloc j hg.1 with ⟨h0, -⟩ | ⟨-, hj⟩
          · linarith [hg.2]
          · exact hj i (Or.inr hv)
        simp [hDi]
    · simp [defectInd, hg]
  calc (diagR D * v - diagR D * v * (diagR D * v)) * (diagR (defectInd p) : Matrix κ κ R)
      = diagR D * v * diagR (defectInd p) - diagR D * v * (diagR D * v * diagR (defectInd p)) := by
        simp only [sub_mul, mul_assoc]
    _ = v * diagR (defectInd fun i => p i ∧ D i = 1) -
          diagR D * v * (v * diagR (defectInd fun i => p i ∧ D i = 1)) := by
        rw [h1, h2]
    _ = _ := by
        rw [mul_sub, sub_mul, h2]
        simp only [mul_assoc]

end Loc

variable [NormOneClass R]

omit [NormedAlgebra ℂ R] in
theorem defect_norm_one_le {κ : Type*} [Fintype κ] [DecidableEq κ] :
    ‖(1 : Matrix κ κ R)‖ ≤ 1 := by
  refine Ell1.matrix_norm_le zero_le_one fun i => ?_
  rw [Finset.sum_eq_single i]
  · rw [one_apply_eq, norm_one]
  · intro j _ hj
    rw [one_apply_ne hj.symm, norm_zero]
  · simp

theorem defect_norm_diagR_le {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ℝ}
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) : ‖(diagR f : Matrix κ κ R)‖ ≤ 1 := by
  refine Ell1.matrix_norm_le zero_le_one fun i => ?_
  rw [Finset.sum_eq_single i]
  · rw [diagR, diagonal_apply_eq, norm_algebraMap', Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (h0 i)]
    exact h1 i
  · intro j _ hj
    rw [diagR, diagonal_apply_ne _ hj.symm, norm_zero]
  · simp

private theorem clutch_entry_estimates {S : Type*} [NormedRing S]
    {Λ δ : ℝ} (hΛ1 : 1 ≤ Λ) (hδ0 : 0 ≤ δ)
    (U V K PS : S) (hKV : K * V = V * K) (hc : (1 - K) * U * K = K * ((1 - K) * U))
    (nU : ‖U‖ ≤ Λ) (nV : ‖V‖ ≤ Λ) (nK : ‖K‖ ≤ Λ) (n1K : ‖1 - K‖ ≤ Λ)
    (PK : ‖PS * K‖ ≤ Λ * δ) (KP : ‖K * PS‖ ≤ Λ * δ)
    (X : Matrix (Fin 2) (Fin 2) S)
    (hX : X = !![-(K * K), -((1 - K) * U * K); -(K * V), K * K]) :
    (∀ a b, ‖X a b‖ ≤ Λ ^ 3) ∧ (∀ a b, ‖PS * X a b‖ ≤ Λ ^ 3 * δ) ∧
      ∀ a b, ‖X a b * PS‖ ≤ Λ ^ 3 * δ := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛ2 : Λ * Λ ≤ Λ ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hΛ0 hΛ0) (sub_nonneg.mpr hΛ1)]
  have q2 : ∀ a b : S, ‖a‖ ≤ Λ → ‖b‖ ≤ Λ →
      ‖a * b‖ ≤ Λ ^ 3 := fun a b ha hb => (norm_mul_le_of_le ha hb).trans hΛ2
  have q3 : ∀ a b c : S, ‖a‖ ≤ Λ → ‖b‖ ≤ Λ → ‖c‖ ≤ Λ →
      ‖a * b * c‖ ≤ Λ ^ 3 := fun a b c ha hb hc =>
    (norm_mul_le_of_le (norm_mul_le_of_le ha hb) hc).trans (le_of_eq (by ring))
  have r2 : ∀ q b : S, ‖q‖ ≤ Λ * δ → ‖b‖ ≤ Λ →
      ‖q * b‖ ≤ Λ ^ 3 * δ := by
    intro q b hq hb
    refine (norm_mul_le_of_le hq hb).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hΛ2 hδ0]
  have r2' : ∀ q b : S, ‖q‖ ≤ Λ * δ → ‖b‖ ≤ Λ →
      ‖b * q‖ ≤ Λ ^ 3 * δ := by
    intro q b hq hb
    refine (norm_mul_le_of_le hb hq).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hΛ2 hδ0]
  have r3 : ∀ q b c : S, ‖q‖ ≤ Λ * δ → ‖b‖ ≤ Λ → ‖c‖ ≤ Λ →
      ‖q * (b * c)‖ ≤ Λ ^ 3 * δ := fun q b c hq hb hc =>
    (norm_mul_le_of_le hq (norm_mul_le_of_le hb hc)).trans (le_of_eq (by ring))
  have r3' : ∀ q b c : S, ‖q‖ ≤ Λ * δ → ‖b‖ ≤ Λ → ‖c‖ ≤ Λ →
      ‖b * c * q‖ ≤ Λ ^ 3 * δ := fun q b c hq hb hc =>
    (norm_mul_le_of_le (norm_mul_le_of_le hb hc) hq).trans (le_of_eq (by ring))
  have eX : ∀ a b, ‖X a b‖ ≤ Λ ^ 3 := by
    rw [hX]
    refine defect_entries _ _ _ _ (fun y => ‖y‖ ≤ Λ ^ 3) ?_ ?_ ?_ ?_
    · show ‖-(K * K)‖ ≤ Λ ^ 3
      rw [norm_neg]
      exact q2 _ _ nK nK
    · show ‖-((1 - K) * U * K)‖ ≤ Λ ^ 3
      rw [norm_neg]
      exact q3 _ _ _ n1K nU nK
    · show ‖-(K * V)‖ ≤ Λ ^ 3
      rw [norm_neg]
      exact q2 _ _ nK nV
    · exact q2 _ _ nK nK
  have lX : ∀ a b, ‖PS * X a b‖ ≤ Λ ^ 3 * δ := by
    rw [hX]
    refine defect_entries _ _ _ _ (fun y => ‖PS * y‖ ≤ Λ ^ 3 * δ) ?_ ?_ ?_ ?_
    · show ‖PS * -(K * K)‖ ≤ Λ ^ 3 * δ
      rw [mul_neg, norm_neg, ← mul_assoc]
      exact r2 _ _ PK nK
    · show ‖PS * -((1 - K) * U * K)‖ ≤ Λ ^ 3 * δ
      rw [mul_neg, norm_neg, hc, ← mul_assoc]
      exact r3 _ _ _ PK n1K nU
    · show ‖PS * -(K * V)‖ ≤ Λ ^ 3 * δ
      rw [mul_neg, norm_neg, ← mul_assoc]
      exact r2 _ _ PK nV
    · show ‖PS * (K * K)‖ ≤ Λ ^ 3 * δ
      rw [← mul_assoc]
      exact r2 _ _ PK nK
  have rX : ∀ a b, ‖X a b * PS‖ ≤ Λ ^ 3 * δ := by
    rw [hX]
    refine defect_entries _ _ _ _ (fun y => ‖y * PS‖ ≤ Λ ^ 3 * δ) ?_ ?_ ?_ ?_
    · show ‖-(K * K) * PS‖ ≤ Λ ^ 3 * δ
      rw [neg_mul, norm_neg, mul_assoc]
      exact r2' _ _ KP nK
    · show ‖-((1 - K) * U * K) * PS‖ ≤ Λ ^ 3 * δ
      rw [neg_mul, norm_neg, mul_assoc]
      exact r3' _ _ _ KP n1K nU
    · show ‖-(K * V) * PS‖ ≤ Λ ^ 3 * δ
      rw [neg_mul, norm_neg, hKV, mul_assoc]
      exact r2' _ _ KP nV
    · show ‖K * K * PS‖ ≤ Λ ^ 3 * δ
      rw [mul_assoc]
      exact r2' _ _ KP nK
  exact ⟨eX,lX,rX⟩

omit [NormedAlgebra ℂ R] in
private theorem step_sandwich_estimates {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Λ δ : ℝ} (hΛ1 : 1 ≤ Λ) (hδ0 : 0 ≤ δ)
    (X P0 : Matrix (Fin 2) (Fin 2) (Matrix (κ × Fin cdim) (κ × Fin cdim) R))
    (PS HS : Matrix (κ × Fin cdim) (κ × Fin cdim) R)
    (T E : Matrix (κ × BI ℂ) (κ × BI ℂ) R)
    (hP0 : P0 = !![1, 0; 0, 0])
    (hEf : E = flat (P0 + X)) (hEE : E * E = E)
    (hTf : T = flat (P0 + diagonal (fun _ => HS) * X * diagonal (fun _ => HS)))
    (nHf : ‖(flat (diagonal (fun _ : Fin 2 => HS)) : Matrix (κ × BI ℂ) (κ × BI ℂ) R)‖ ≤ 1)
    (nHS : ‖HS‖ ≤ 1) (n1HS : ‖1 - HS‖ ≤ 1)
    (hHP1 : (1 - HS) * PS = 1 - HS) (hHP2 : PS * (1 - HS) = 1 - HS)
    (eX : ∀ a b, ‖X a b‖ ≤ Λ ^ 3)
    (lX : ∀ a b, ‖PS * X a b‖ ≤ Λ ^ 3 * δ)
    (rX : ∀ a b, ‖X a b * PS‖ ≤ Λ ^ 3 * δ) :
    ‖T‖ ≤ 5 * Λ ^ 3 ∧ ‖T - T * T‖ ≤ 88 * Λ ^ 6 * δ := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛ3 : 1 ≤ Λ ^ 3 := one_le_pow₀ hΛ1
  have hΛ3δ : 0 ≤ Λ ^ 3 * δ := mul_nonneg (by linarith) hδ0
  have nX : ‖(flat X : Matrix (κ × BI ℂ) (κ × BI ℂ) R)‖ ≤ 4 * Λ ^ 3 := by
    refine (defect_norm_flat_le _).trans ?_
    calc ∑ a, ∑ b, ‖X a b‖ ≤ ∑ a : Fin 2, ∑ b : Fin 2, Λ ^ 3 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => eX a b
      _ = 4 * Λ ^ 3 := by simp only [Fin.sum_univ_two]; ring
  have nP0 : ‖(flat P0 : Matrix (κ × BI ℂ) (κ × BI ℂ) R)‖ ≤ 1 := by
    rw [hP0]
    refine (defect_norm_flat_le _).trans ?_
    simpa [Fin.sum_univ_two] using (defect_norm_one_le (R := R) (κ := κ × Fin cdim))
  have nE : ‖E‖ ≤ 1 + 4 * Λ ^ 3 := by
    rw [hEf, map_add]
    exact (norm_add_le _ _).trans (add_le_add nP0 nX)
  have nT : ‖T‖ ≤ 1 + 4 * Λ ^ 3 := by
    rw [hTf, map_add, map_mul, map_mul]
    refine (norm_add_le _ _).trans (add_le_add nP0 ?_)
    refine norm_mul₃_le.trans ?_
    have := mul_le_mul (mul_le_mul nHf nX (norm_nonneg _) zero_le_one) nHf (norm_nonneg _)
      (by linarith)
    linarith
  have hTE : T - E = flat (diagonal (fun _ => HS) * X * diagonal (fun _ => HS) - X) := by
    rw [hTf, hEf, map_sub, map_add, map_add]
    abel
  have nTE : ‖T - E‖ ≤ 8 * (Λ ^ 3 * δ) := by
    rw [hTE]
    refine (defect_norm_flat_le _).trans ?_
    calc ∑ a : Fin 2, ∑ b : Fin 2, ‖(diagonal (fun _ : Fin 2 => HS) * X * diagonal (fun _ : Fin 2 => HS) - X) a b‖
        = ∑ a, ∑ b, ‖HS * X a b * HS - X a b‖ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.sub_apply, mul_diagonal, diagonal_mul]
      _ ≤ ∑ a : Fin 2, ∑ b : Fin 2, 2 * (Λ ^ 3 * δ) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have := defect_sandwich (X := X a b) hHP1 hHP2 nHS n1HS
          linarith [lX a b, rX a b]
      _ = 8 * (Λ ^ 3 * δ) := by simp only [Fin.sum_univ_two]; ring
  have key : T - T * T = (T - E) - E * (T - E) - (T - E) * T + (E - E * E) := by noncomm_ring
  rw [hEE, sub_self, add_zero] at key
  have h1 : ‖T - T * T‖ ≤ ‖T - E‖ + ‖E‖ * ‖T - E‖ + ‖T - E‖ * ‖T‖ := by
    rw [key]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add le_rfl (norm_mul_le _ _))) (norm_mul_le _ _))
  have h2 := mul_le_mul nE nTE (norm_nonneg _) (by linarith)
  have h3 := mul_le_mul nTE nT (norm_nonneg _) (by linarith)
  have h4 : Λ ^ 3 * δ ≤ Λ ^ 6 * δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ1 (by norm_num)) hδ0
  exact ⟨by linarith, by nlinarith⟩

theorem defect_step {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ} (hβ : 1 ≤ β)
    {Y Y' : Matrix (Fin cdim) (Fin cdim) ℂ} (hYY' : Y * Y' = 1) (hY'Y : Y' * Y = 1)
    (hY : ‖Y - 1‖ ≤ β) (hY' : ‖Y' - 1‖ ≤ β) (v : Matrix κ κ R) (D H : κ → ℝ)
    (hD0 : ∀ i, 0 ≤ D i) (hD1 : ∀ i, D i ≤ 1) (hH0 : ∀ i, 0 ≤ H i) (hH1 : ∀ i, H i ≤ 1)
    (p : κ → Prop) (hHp : ∀ i, H i ≠ 1 → p i)
    (hloc : ∀ i, p i → (D i = 0 ∧ ∀ j, (v i j ≠ 0 ∨ v j i ≠ 0) → D j = 0) ∨
      (D i = 1 ∧ ∀ j, (v i j ≠ 0 ∨ v j i ≠ 0) → D j = 1)) :
    ‖step v D H Y Y'‖ ≤ 5 * (5 * β * (1 + ‖v‖) ^ 2) ^ 3 ∧
      ‖step v D H Y Y' - step v D H Y Y' * step v D H Y Y'‖ ≤
        88 * (5 * β * (1 + ‖v‖) ^ 2) ^ 6 * ‖v - v * v‖ := by
  have hs1 : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
  have hβs : 1 ≤ β * (1 + ‖v‖) ^ 2 := one_le_mul_of_one_le_of_one_le hβ (one_le_pow₀ hs1)
  have hvs : ‖v‖ ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
  have hvs2 : ‖v‖ * ‖v‖ ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
  have hβ0 : 0 ≤ β := by linarith
  have nM : ‖diagR D * v‖ ≤ ‖v‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (defect_norm_diagR_le hD0 hD1))
  have nMM : ‖diagR D * v - diagR D * v * (diagR D * v)‖ ≤ 2 * (1 + ‖v‖) ^ 2 := by
    have h1 := norm_sub_le (diagR D * v) (diagR D * v * (diagR D * v))
    have h2 := norm_mul_le (diagR D * v) (diagR D * v)
    have h3 := mul_le_mul nM nM (norm_nonneg _) (norm_nonneg _)
    linarith
  have nZ : ‖(Y - 1) + (Y' - 1)‖ ≤ 2 * β := by linarith [norm_add_le (Y - 1) (Y' - 1)]
  have n1 : ‖(1 : Matrix (κ × Fin cdim) (κ × Fin cdim) R)‖ ≤ 1 := defect_norm_one_le
  have nB : ∀ y : Matrix (Fin cdim) (Fin cdim) ℂ, ‖y - 1‖ ≤ β →
      ‖1 + skron (diagR D * v) (y - 1)‖ ≤ 5 * β * (1 + ‖v‖) ^ 2 := by
    intro y hy
    have h1 := norm_add_le (1 : Matrix (κ × Fin cdim) (κ × Fin cdim) R) (skron (diagR D * v) (y - 1))
    have h2 := defect_norm_skron_le (diagR D * v) (y - 1)
    have h3 := mul_le_mul hy nM (norm_nonneg _) hβ0
    have h4 := mul_le_mul_of_nonneg_left hvs hβ0
    linarith
  set Λ := 5 * β * (1 + ‖v‖) ^ 2 with hΛ
  set δ := ‖v - v * v‖ with hδ
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; linarith
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛδ : 2 * β * δ ≤ Λ * δ := mul_le_mul_of_nonneg_right (by
    rw [hΛ]
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hs1) hβ0]) hδ0
  obtain ⟨U, hU⟩ : ∃ U, bottU v D Y = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, bottU v D Y' = V := ⟨_, rfl⟩
  have hUe : U = 1 + skron (diagR D * v) (Y - 1) := hU.symm
  have hVe : V = 1 + skron (diagR D * v) (Y' - 1) := hV.symm
  have nU : ‖U‖ ≤ Λ := by rw [hUe]; exact nB Y hY
  have nV : ‖V‖ ≤ Λ := by rw [hVe]; exact nB Y' hY'
  have hK0 : U * V - 1 =
      skron (diagR D * v - diagR D * v * (diagR D * v)) ((Y - 1) + (Y' - 1)) := by
    rw [hUe, hVe]
    exact defect_UV _ hYY'
  have hVU : V * U = U * V := by
    have h := defect_UV (diagR D * v) hY'Y
    rw [← hVe, ← hUe, add_comm (Y' - 1)] at h
    exact sub_left_inj.mp (h.trans hK0.symm)
  obtain ⟨K, hKdef⟩ : ∃ K, U * V - 1 = K := ⟨_, rfl⟩
  rw [hKdef] at hK0
  have hKU : K * U = U * K := by
    rw [← hKdef]
    calc (U * V - 1) * U = U * (V * U) - U := by noncomm_ring
      _ = U * (U * V - 1) := by rw [hVU]; noncomm_ring
  have hKV : K * V = V * K := by
    rw [← hKdef]
    calc (U * V - 1) * V = U * V * V - V := by noncomm_ring
      _ = V * U * V - V := by rw [hVU]
      _ = V * (U * V - 1) := by noncomm_ring
  have hc : (1 - K) * U * K = K * ((1 - K) * U) := by
    calc (1 - K) * U * K = (1 - K) * (K * U) := by rw [mul_assoc, hKU]
      _ = K * ((1 - K) * U) := by noncomm_ring
  have nK : ‖K‖ ≤ Λ := by
    have h : ‖K‖ ≤ 4 * β * (1 + ‖v‖) ^ 2 := by
      rw [hK0]
      refine (defect_norm_skron_le _ _).trans ?_
      have := mul_le_mul nZ nMM (norm_nonneg _) (by linarith)
      linarith
    rw [hΛ]
    linarith
  have n1K : ‖1 - K‖ ≤ Λ := by
    have h : ‖K‖ ≤ 4 * β * (1 + ‖v‖) ^ 2 := by
      rw [hK0]
      refine (defect_norm_skron_le _ _).trans ?_
      have := mul_le_mul nZ nMM (norm_nonneg _) (by linarith)
      linarith
    have := norm_sub_le (1 : Matrix (κ × Fin cdim) (κ × Fin cdim) R) K
    rw [hΛ]
    linarith
  have PK : ‖(diagR (fun x : κ × Fin cdim => defectInd p x.1) :
      Matrix (κ × Fin cdim) (κ × Fin cdim) R) * K‖ ≤ Λ * δ := by
    rw [hK0, defect_diagR_skron, defect_left v D p hloc]
    refine (defect_norm_skron_le _ _).trans ?_
    have h1 : ‖(diagR (defectInd fun i => p i ∧ D i = 1) : Matrix κ κ R) * (v - v * v)‖ ≤ δ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (defect_norm_diagR_le (defectInd_nonneg _) (defectInd_le_one _)))
    have h2 := mul_le_mul nZ h1 (norm_nonneg _) (by linarith)
    linarith
  have KP : ‖K * (diagR (fun x : κ × Fin cdim => defectInd p x.1) :
      Matrix (κ × Fin cdim) (κ × Fin cdim) R)‖ ≤ Λ * δ := by
    rw [hK0, defect_skron_diagR, defect_right v D p hloc]
    refine (defect_norm_skron_le _ _).trans ?_
    have h1 : ‖(diagR D : Matrix κ κ R) * (v - v * v) *
        diagR (defectInd fun i => p i ∧ D i = 1)‖ ≤ δ := by
      refine norm_mul₃_le.trans ?_
      have a1 := defect_norm_diagR_le (R := R) hD0 hD1
      have a2 := defect_norm_diagR_le (R := R) (κ := κ)
        (defectInd_nonneg (fun i => p i ∧ D i = 1)) (defectInd_le_one _)
      have := mul_le_mul (mul_le_mul_of_nonneg_right a1 (norm_nonneg (v - v * v))) a2
        (norm_nonneg _) (by positivity)
      linarith
    have h2 := mul_le_mul nZ h1 (norm_nonneg _) (by linarith)
    linarith
  have hcl : clutch U V = !![1, 0; 0, 0] + !![-(K * K), -((1 - K) * U * K); -(K * V), K * K] := by
    have h := defect_clutch_sub U V
    rw [hVU, hKdef] at h
    rw [← h]
    abel
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin 2) (Fin 2) (Matrix (κ × Fin cdim) (κ × Fin cdim) R),
      X = !![-(K * K), -((1 - K) * U * K); -(K * V), K * K] := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0 : Matrix (Fin 2) (Fin 2) (Matrix (κ × Fin cdim) (κ × Fin cdim) R),
      P0 = !![1, 0; 0, 0] := ⟨_, rfl⟩
  rw [← hX, ← hP0] at hcl
  have hEf : clutchE v D Y Y' = flat (P0 + X) := by
    show flat (clutch (bottU v D Y) (bottU v D Y')) = _
    rw [hU, hV, hcl]
  have hEE : clutchE v D Y Y' * clutchE v D Y Y' = clutchE v D Y Y' := by
    show flat (clutch (bottU v D Y) (bottU v D Y')) * flat (clutch (bottU v D Y) (bottU v D Y')) =
      flat (clutch (bottU v D Y) (bottU v D Y'))
    rw [← map_mul, clutch_idem]
  have hb : (baseE : Matrix (κ × BI ℂ) (κ × BI ℂ) R) = flat P0 := by
    rw [hP0]
    exact defect_baseE
  have hTf : step v D H Y Y' = flat (P0 + diagonal (fun _ => (diagR fun x : κ × Fin cdim => H x.1 :
      Matrix (κ × Fin cdim) (κ × Fin cdim) R)) * X *
        diagonal (fun _ => (diagR fun x : κ × Fin cdim => H x.1 :
          Matrix (κ × Fin cdim) (κ × Fin cdim) R))) := by
    show baseE + diagR (fun x : κ × BI ℂ => H x.1) * (clutchE v D Y Y' - baseE) *
      diagR (fun x : κ × BI ℂ => H x.1) = _
    rw [hEf, hb, ← defect_flat_diag H]
    simp only [map_add, map_mul, add_sub_cancel_left]
  have nHf : ‖(flat (diagonal fun _ => (diagR fun x : κ × Fin cdim => H x.1 :
      Matrix (κ × Fin cdim) (κ × Fin cdim) R)) : Matrix (κ × BI ℂ) (κ × BI ℂ) R)‖ ≤ 1 := by
    rw [defect_flat_diag]
    exact defect_norm_diagR_le (fun x => hH0 x.1) (fun x => hH1 x.1)
  have nHS : ‖(diagR fun x : κ × Fin cdim => H x.1 : Matrix (κ × Fin cdim) (κ × Fin cdim) R)‖ ≤ 1 :=
    defect_norm_diagR_le (fun x => hH0 x.1) (fun x => hH1 x.1)
  have n1HS : ‖(1 - diagR fun x : κ × Fin cdim => H x.1 :
      Matrix (κ × Fin cdim) (κ × Fin cdim) R)‖ ≤ 1 := by
    rw [defect_one_sub_diagR]
    exact defect_norm_diagR_le (fun x => by linarith [hH1 x.1]) (fun x => by linarith [hH0 x.1])
  obtain ⟨hHP1, hHP2⟩ := defect_HP (R := R) (γ := Fin cdim) H p hHp
  generalize (diagR fun x : κ × Fin cdim => defectInd p x.1 :
    Matrix (κ × Fin cdim) (κ × Fin cdim) R) = PS at PK KP hHP1 hHP2
  generalize (diagR fun x : κ × Fin cdim => H x.1 :
    Matrix (κ × Fin cdim) (κ × Fin cdim) R) = HS at hTf nHf nHS n1HS hHP1 hHP2
  generalize step v D H Y Y' = T at hTf ⊢
  generalize clutchE v D Y Y' = E at hEf hEE
  obtain ⟨eX,lX,rX⟩ := clutch_entry_estimates hΛ1 hδ0 U V K PS hKV hc nU nV nK n1K PK KP X hX
  exact step_sandwich_estimates hΛ1 hδ0 X P0 PS HS T E hP0 hEf hEE hTf
    nHf nHS n1HS hHP1 hHP2 eX lX rX

end Defect

end Bost.Graph.Bott
