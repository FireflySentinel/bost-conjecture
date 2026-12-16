import Bost.An.Channel.Pattern

/-!
# The terminal centre field
-/

open scoped BigOperators ContDiff

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Bost.An

variable {H : Type} [Group H]

/-- Composition with a smooth function of one variable. -/
theorem Db.comp {F : (H →₀ ℝ) → ℝ} (hF : Sm F) {B : ℝ} (hB : 0 ≤ B) :
    ∀ {n : ℕ} {φ : ℝ → ℝ}, Db n B (fun _ => 1) F → ContDiff ℝ ∞ φ →
      (∀ k : ℕ, ∃ C : ℝ, ∀ P, IsProb P → |iteratedDeriv k φ (F P)| ≤ C) →
      ∃ C : ℝ, 0 ≤ C ∧ Db n C (fun _ => 1) fun P => φ (F P) := by
  intro n
  induction n with
  | zero =>
    intro φ _ _ h
    obtain ⟨C, hC⟩ := h 0
    exact ⟨|C|, abs_nonneg _, fun P hP => by simpa using (hC P hP).trans (le_abs_self C)⟩
  | succ n ih =>
    intro φ h hφ hb
    obtain ⟨C, hC⟩ := hb 0
    obtain ⟨C', hC'0, hC'⟩ := ih h.pred (contDiff_infty_iff_deriv.1 hφ).2 fun k => by
      obtain ⟨C, hC⟩ := hb (k + 1)
      exact ⟨C, fun P hP => by rw [← iteratedDeriv_succ']; exact hC P hP⟩
    refine ⟨|C| + 2 ^ n * (C' * B), by positivity, fun P hP => ?_, fun a b => ?_⟩
    · have := (hC P hP).trans (le_abs_self C)
      simp only [iteratedDeriv_zero] at this
      have h2 : 0 ≤ 2 ^ n * (C' * B) := by positivity
      linarith
    · have h1 := Db.mul hC'0 hB (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
        (Sm.comp (contDiff_infty_iff_deriv.1 hφ).2 hF) (hF.Dd (jump a b)) hC' (h.2 a b)
      refine (h1.congr fun P => Dd_comp hφ hF _ _).weaken fun P _ => ?_
      have := abs_nonneg C
      linarith

theorem finsum_abs_le {ι : Type*} {f g : ι → ℝ} (h : ∀ i, |f i| ≤ g i)
    (hg : (Function.support g).Finite) : ∑ᶠ i, |f i| ≤ ∑ᶠ i, g i := by
  have hz : ∀ i, i ∉ hg.toFinset → g i = 0 := fun i hi => by simpa using hi
  rw [finsum_eq_sum_of_support_subset (s := hg.toFinset) g (by simp),
    finsum_eq_sum_of_support_subset (s := hg.toFinset) (fun i => |f i|) ?_]
  · exact Finset.sum_le_sum fun i _ => h i
  · intro i hi
    by_contra h1
    have h2 := h i
    rw [hz i h1] at h2
    exact hi (le_antisymm h2 (abs_nonneg _))

/-- The indicator weight of the centres with score `> 1/2`. -/
def wt (L : WordLen H) (r : ℝ) (y : H) (P : H →₀ ℝ) : ℝ := if 1 / 2 < score L r P y then 1 else 0

theorem wt_nonneg (L : WordLen H) (r : ℝ) (y : H) (P : H →₀ ℝ) : 0 ≤ wt L r y P := by
  unfold wt; split_ifs <;> norm_num

theorem sum_wt_le (L : WordLen H) {r : ℕ} (hr : 1 ≤ r) {P : H →₀ ℝ} (hP : IsProb P) (T : Finset H) :
    ∑ y ∈ T, wt L r y P ≤ (ballF L (4 * r)).card := by
  obtain ⟨T', hT', hc⟩ := centres_card (L := L) hr hP
  unfold wt
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (T.filter fun y => 1 / 2 < score L r P y) ⊆ T' := fun y hy =>
    (hT' y).2 (Finset.mem_filter.1 hy).2
  exact_mod_cast (Finset.card_le_card this).trans hc

theorem wt_finite (L : WordLen H) {r : ℕ} (hr : 1 ≤ r) {P : H →₀ ℝ} (hP : IsProb P) :
    (Function.support fun y => wt L r y P).Finite := by
  obtain ⟨T', hT', hc⟩ := centres_card (L := L) hr hP
  refine T'.finite_toSet.subset fun y hy => ?_
  refine (hT' y).2 ?_
  by_contra h
  exact hy (by simp only [wt, ite_eq_right h])

theorem finsum_wt_le (L : WordLen H) {r : ℕ} (hr : 1 ≤ r) {P : H →₀ ℝ} (hP : IsProb P) :
    ∑ᶠ y, wt L r y P ≤ (ballF L (4 * r)).card := by
  rw [finsum_eq_sum_of_support_subset (s := (wt_finite L hr hP).toFinset) _ (by simp)]
  exact sum_wt_le L hr hP _

theorem exists_centreField' (L : WordLen H) (r : ℕ) (hr : 1 ≤ r) :
    ∃ (N : ℕ) (B : ℝ), Nonempty (CentreField L r N B) := by
  classical
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set m : ℕ := (ballF L (4 * r)).card
  obtain ⟨θ, -, hθ, -, -⟩ := exists_cut (a := 0.58) (b := 0.69) (by norm_num)
  set f : H → (H →₀ ℝ) → ℝ := fun y P => θ (score L r P y) with hf
  have hfS : ∀ y, Sm (f y) := fun y => Sm.comp hθ.smooth (Sm_score y)
  have hfL : LF f := fun S => by
    obtain ⟨T, hT⟩ := score_LF (L := L) hr' S
    exact ⟨T, fun P hP y hy => by simp only [hf, hT P hP y hy]; exact hθ.zero _ (by norm_num)⟩
  have hf0 : ∀ y P, 0 ≤ f y P := fun y P => hθ.nonneg _
  set s : (H →₀ ℝ) → ℝ := fun P => ∑ᶠ y, f y P with hs
  have hsS : Sm s := Sm.finsum hfL hfS
  have hs0 : ∀ P, 0 ≤ s P := fun P => finsum_nonneg fun y => hf0 y P
  set ρ : ℝ → ℝ := fun t => Real.smoothTransition (2 - 2 * t) with hρ
  have hρS : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hρ0 : ∀ t, 0 ≤ ρ t := fun t => Real.smoothTransition.nonneg _
  set Z : (H →₀ ℝ) → ℝ := fun P => s P + ρ (s P) with hZ
  have hZS : Sm Z := hsS.add (Sm.comp hρS hsS)
  have hZh : ∀ P, 1 / 2 ≤ Z P := fun P => by
    by_cases h : s P ≤ 1 / 2
    · have : ρ (s P) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simp only [hZ, this]; linarith [hs0 P]
    · simp only [hZ]; linarith [hρ0 (s P)]
  have hZ0 : ∀ P, 0 < Z P := fun P => by linarith [hZh P]
  have hZs : ∀ P, s P ≤ Z P := fun P => by simp only [hZ]; linarith [hρ0 (s P)]
  -- derivative bounds
  obtain ⟨K, hK, hKb⟩ := hθ.db (H := H) (by norm_num) 4
  have hfD : ∀ y, Db 4 K (wt L r y) (f y) := fun y => hKb L r y
  have hsD : Db 4 (K * m) (fun _ => 1) s :=
    (Db.finsum (fun P hP => wt_finite L hr hP) hfL hfS hfD).weaken fun P hP => by
      rw [mul_one]; exact mul_le_mul_of_nonneg_left (finsum_wt_le L hr hP) (by linarith)
  obtain ⟨C, hC0, hC⟩ := Db.comp hsS (by positivity) hsD hρS fun k => by
    have hc : Continuous (iteratedDeriv k ρ) :=
      hρS.continuous_iteratedDeriv k (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
      (s := Set.Icc (0 : ℝ) (K * m))
    refine ⟨C, fun P hP => hC _ ⟨hs0 P, ?_⟩⟩
    have := hsD.zero P hP
    rw [abs_of_nonneg (hs0 P), mul_one] at this
    exact this
  set BZ : ℝ := 1 + 2 * (K * m + C)
  have hKm : 0 ≤ K * m := by positivity
  have hBZ : 1 ≤ BZ := by simp only [BZ]; linarith
  have hZD : Db 4 BZ Z Z := (Db.add hsS (Sm.comp hρS hsS) hsD hC).weaken fun P hP => by
    have h1 := hZh P
    have : (K * m + C) * 1 ≤ (K * m + C) * (2 * Z P) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    simp only [BZ]
    nlinarith
  obtain ⟨K', k, hK', hinv⟩ := Db.inv (H := H) 4
  have hiD := hinv BZ Z hBZ hZS hZ0 hZD
  have hYD : ∀ y, Db 4 (2 ^ 4 * (K * (K' * BZ ^ k))) (fun P => wt L r y P * (Z P)⁻¹)
      fun P => f y P * (Z P)⁻¹ := fun y =>
    Db.mul (by linarith) (by positivity) (fun P _ => wt_nonneg L r y P)
      (fun P _ => (inv_pos.2 (hZ0 P)).le) (hfS y) (hZS.inv fun P => (hZ0 P).ne') (hfD y) hiD
  have hsum : ∀ P, ∑ᶠ y, f y P * (Z P)⁻¹ = s P * (Z P)⁻¹ := fun P => by
    rw [hs, ← finsum_mul]
  refine ⟨m, 2 ^ 4 * (K * (K' * BZ ^ k)) * (2 * m), ⟨{
    Y := fun P y => f y P * (Z P)⁻¹
    patterns := pattern_centre L hr θ ρ (hθ.zero _ (by norm_num))
    equivar := fun g P y => ?_
    supp := fun P y h => ?_
    smooth := fun S y => (hfS y).mul (hZS.inv fun P => (hZ0 P).ne') S
    nonneg := fun P _ y => mul_nonneg (hf0 y P) (inv_pos.2 (hZ0 P)).le
    prob := fun P hP hq => ?_
    mass := fun P hP => ?_
    card := fun P hP => ?_
    deriv_bound := fun P hP js hj => ?_ }⟩⟩
  · have h1 : ∀ y, f (g * y) (tr g P) = f y P := fun y => by simp only [hf, score_tr]
    have h2 : s (tr g P) = s P := by
      simp only [hs]
      rw [← finsum_comp_equiv (Equiv.mulLeft g)]
      exact finsum_congr h1
    simp only [h1, hZ, h2]
  · by_contra h1
    exact h (by simp only [hf, hθ.zero _ (not_lt.1 h1), zero_mul])
  · rw [hsum]
    obtain ⟨y, hy⟩ := exists_qmax (L := L) hr' P
    have h1 : f y P = 1 := hθ.one _ (by rw [hy]; linarith)
    have h2 : 1 ≤ s P := by
      rw [← h1]
      exact single_le_finsum y (hfL.finite P) fun z => hf0 z P
    have h3 : ρ (s P) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have h4 : Z P = s P := by simp only [hZ, h3, add_zero]
    rw [h4, mul_inv_cancel₀ (by linarith)]
  · rw [hsum, ← div_eq_mul_inv, div_le_one (hZ0 P)]
    exact hZs P
  · obtain ⟨T, hT, hc⟩ := centres_card (L := L) hr hP
    have hsub : {y | 0.58 < score L r P y} ⊆ (T : Set H) := fun y hy =>
      (hT y).2 (lt_trans (by norm_num) hy)
    refine ⟨T.finite_toSet.subset hsub, ?_⟩
    exact (Set.ncard_le_ncard hsub T.finite_toSet).trans (by rw [Set.ncard_coe_finset]; exact hc)
  · set A : ℝ := 2 ^ 4 * (K * (K' * BZ ^ k))
    have hA : 0 ≤ A := by positivity
    have h1 : ∀ y, |dirD (fun P y => f y P * (Z P)⁻¹) (js.map fun j => jump j.1 j.2) P y| ≤
        A * 2 * wt L r y P := fun y => by
      refine (dirD_le y (hYD y) js hj P hP).trans ?_
      have h2 : (Z P)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (hZ0 P) (by norm_num)]; linarith [hZh P]
      calc A * (wt L r y P * (Z P)⁻¹) ≤ A * (wt L r y P * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (wt_nonneg L r y P)) hA
        _ = _ := by ring
    refine (finsum_abs_le h1 ((wt_finite L hr hP).subset fun y hy h => hy (by simp [h]))).trans ?_
    rw [← mul_finsum, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (finsum_wt_le L hr hP) (by positivity)

end Bost.An
