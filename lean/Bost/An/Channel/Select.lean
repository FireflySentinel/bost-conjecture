import Bost.An.Channel.Centre

/-!
# Selectors

The normalised exponential weights of [5, (4.11)] and their estimates [5, Lemma 4.4].
-/

open scoped BigOperators ContDiff

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Bost.An

variable {H : Type} [Group H]

/-- The unnormalised weight. -/
def sW (L : WordLen H) (r : ℝ) (φ : ℝ → ℝ) (N θ : ℝ) (P : H →₀ ℝ) (y : H) : ℝ :=
  φ (score L r P y) * Real.exp (N * (score L r P y - θ))

/-- The partition function. -/
def sZ (L : WordLen H) (r : ℝ) (φ : ℝ → ℝ) (N θ : ℝ) (P : H →₀ ℝ) : ℝ := 1 + ∑ᶠ y, sW L r φ N θ P y

/-- The selector. -/
def sel (L : WordLen H) (r : ℝ) (φ : ℝ → ℝ) (N θ : ℝ) (P : H →₀ ℝ) (y : H) : ℝ :=
  sW L r φ N θ P y * (sZ L r φ N θ P)⁻¹

section

variable {L : WordLen H} {r : ℕ} (hr : 1 ≤ r) {φ : ℝ → ℝ} {a b N θ : ℝ} (hφ : Cut φ a b) (ha : 1 / 2 < a)
include hr hφ ha

theorem sW_nonneg (P : H →₀ ℝ) (y : H) : 0 ≤ sW L r φ N θ P y :=
  mul_nonneg (hφ.nonneg _) (Real.exp_pos _).le

theorem sW_pos_score {P : H →₀ ℝ} {y : H} (h : sW L r φ N θ P y ≠ 0) : a < score L r P y := by
  by_contra h1
  exact h (by rw [sW, hφ.zero _ (not_lt.1 h1), zero_mul])

theorem sW_LF : LF fun y P => sW L r φ N θ P y := fun S => by
  obtain ⟨T, hT⟩ := score_LF (L := L) (r := r) (by exact_mod_cast hr) S
  refine ⟨T, fun P hP y hy => ?_⟩
  by_contra h
  have := sW_pos_score hr hφ ha h
  rw [hT P hP y hy] at this
  linarith

theorem Sm_sW (y : H) : Sm fun P => sW L r φ N θ P y :=
  (Sm.comp hφ.smooth (Sm_score y)).mul
    (Sm.comp (φ := fun s => Real.exp (N * (s - θ))) (by fun_prop) (Sm_score y))

theorem one_le_sZ (P : H →₀ ℝ) : 1 ≤ sZ L r φ N θ P := by
  have : 0 ≤ ∑ᶠ y, sW L r φ N θ P y := finsum_nonneg fun y => sW_nonneg hr hφ ha P y
  unfold sZ; linarith

theorem sZ_pos (P : H →₀ ℝ) : 0 < sZ L r φ N θ P := zero_lt_one.trans_le (one_le_sZ hr hφ ha P)

theorem Sm_sZ : Sm (sZ L r φ N θ) :=
  (Sm.const 1).add (Sm.finsum (sW_LF hr hφ ha) (Sm_sW hr hφ ha))

theorem Sm_sel (y : H) : Sm fun P => sel L r φ N θ P y :=
  (Sm_sW hr hφ ha y).mul ((Sm_sZ hr hφ ha).inv fun P => (sZ_pos hr hφ ha P).ne')

theorem sel_nonneg (P : H →₀ ℝ) (y : H) : 0 ≤ sel L r φ N θ P y :=
  mul_nonneg (sW_nonneg hr hφ ha P y) (inv_pos.2 (sZ_pos hr hφ ha P)).le

theorem sel_LF : LF fun y P => sel L r φ N θ P y := fun S => by
  obtain ⟨T, hT⟩ := sW_LF (L := L) (N := N) (θ := θ) hr hφ ha S
  exact ⟨T, fun P hP y hy => by exact mul_eq_zero_of_left (hT P hP y hy) _⟩

theorem sel_pos_score {P : H →₀ ℝ} {y : H} (h : sel L r φ N θ P y ≠ 0) : a < score L r P y :=
  sW_pos_score hr hφ ha (left_ne_zero_of_mul h)

theorem sW_tr (g : H) (P : H →₀ ℝ) (y : H) :
    sW L r φ N θ (tr g P) (g * y) = sW L r φ N θ P y := by simp only [sW, score_tr]

theorem sZ_tr (g : H) (P : H →₀ ℝ) : sZ L r φ N θ (tr g P) = sZ L r φ N θ P := by
  unfold sZ
  rw [← finsum_comp_equiv (Equiv.mulLeft g)]
  congr 1
  exact finsum_congr fun y => sW_tr hr hφ ha g P y

theorem sel_tr (g : H) (P : H →₀ ℝ) (y : H) :
    sel L r φ N θ (tr g P) (g * y) = sel L r φ N θ P y := by
  unfold sel; rw [sW_tr hr hφ ha, sZ_tr hr hφ ha]

/-- The partition function as a finite sum. -/
theorem sZ_eq {P : H →₀ ℝ} {T : Finset H} (hT : ∀ y, y ∉ T → sW L r φ N θ P y = 0) :
    sZ L r φ N θ P = 1 + ∑ y ∈ T, sW L r φ N θ P y := by
  unfold sZ
  rw [finsum_eq_sum_of_support_subset]
  intro y hy
  by_contra h
  exact hy (hT y h)

theorem sW_eq_zero_of_sel {P : H →₀ ℝ} {y : H} (h : sel L r φ N θ P y = 0) : sW L r φ N θ P y = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · exact h
  · exact absurd h (inv_ne_zero (sZ_pos hr hφ ha P).ne')

theorem sum_sel {P : H →₀ ℝ} {T : Finset H} (hT : ∀ y, y ∉ T → sel L r φ N θ P y = 0) :
    ∑ y ∈ T, sel L r φ N θ P y = 1 - (sZ L r φ N θ P)⁻¹ := by
  have h1 := sZ_eq hr hφ ha (N := N) (θ := θ) fun y hy => sW_eq_zero_of_sel hr hφ ha (hT y hy)
  have h2 := (sZ_pos (L := L) (N := N) (θ := θ) hr hφ ha P).ne'
  unfold sel
  rw [← Finset.sum_mul]
  have h3 : ∑ y ∈ T, sW L r φ N θ P y = sZ L r φ N θ P - 1 := by rw [h1]; ring
  rw [h3, sub_mul, mul_inv_cancel₀ h2, one_mul]

theorem sum_sel_le (P : H →₀ ℝ) (T : Finset H) : ∑ y ∈ T, sel L r φ N θ P y ≤ 1 := by
  classical
  obtain ⟨T', hT'⟩ := sel_LF (L := L) (N := N) (θ := θ) hr hφ ha P.support
  have h1 := sum_sel hr hφ ha (N := N) (θ := θ) (P := P) (T := T ∪ T') fun y hy =>
    hT' P subset_rfl y fun h => hy (Finset.mem_union_right _ h)
  have h2 := inv_pos.2 (sZ_pos (L := L) (N := N) (θ := θ) hr hφ ha P)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := T'))
    fun y _ _ => sel_nonneg hr hφ ha P y).trans ?_
  linarith

/-! ### Concentration -/

theorem sW_le_exp {P : H →₀ ℝ} (y : H) :
    sW L r φ N θ P y ≤ wt L r y P * Real.exp (N * (score L r P y - θ)) := by
  unfold wt
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (hφ.le_one _) (Real.exp_pos _).le
  · rw [zero_mul]; unfold sW
    rw [hφ.zero _ (by linarith [not_lt.1 h]), zero_mul]

theorem sel_bad (hN : 0 ≤ N) {P : H →₀ ℝ} {t ε : ℝ} (ht : Real.exp (N * (t - θ)) ≤ sZ L r φ N θ P)
    {y : H} (hy : score L r P y < t - ε) : sel L r φ N θ P y ≤ wt L r y P * Real.exp (-(N * ε)) := by
  have hZ := sZ_pos (L := L) (N := N) (θ := θ) hr hφ ha P
  unfold sel
  rw [← div_eq_mul_inv, div_le_iff₀ hZ]
  refine (sW_le_exp hr hφ ha y).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg L r y P)
  calc Real.exp (N * (score L r P y - θ)) ≤ Real.exp (-(N * ε) + N * (t - θ)) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith
    _ = Real.exp (-(N * ε)) * Real.exp (N * (t - θ)) := Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le

/-- The averages of a function which is at least `c` at all centres of score `≥ t - ε`. -/
theorem sel_avg (hN : 0 ≤ N) {P : H →₀ ℝ} (hP : IsProb P) {t ε c : ℝ}
    (ht : Real.exp (N * (t - θ)) ≤ sZ L r φ N θ P) (g : H → ℝ)
    (h1 : ∀ y, t - ε ≤ score L r P y → c ≤ g y) (h2 : ∀ y, c - 1 ≤ g y) (T : Finset H) :
    c * ∑ y ∈ T, sel L r φ N θ P y - (ballF L (4 * r)).card * Real.exp (-(N * ε)) ≤
      ∑ y ∈ T, sel L r φ N θ P y * g y := by
  have h3 : ∑ y ∈ T, (c * sel L r φ N θ P y - wt L r y P * Real.exp (-(N * ε))) ≤
      ∑ y ∈ T, sel L r φ N θ P y * g y := by
    refine Finset.sum_le_sum fun y _ => ?_
    have h0 := sel_nonneg (L := L) (N := N) (θ := θ) hr hφ ha P y
    by_cases h : t - ε ≤ score L r P y
    · have := mul_nonneg (wt_nonneg L r y P) (Real.exp_pos (-(N * ε))).le
      nlinarith [h1 y h]
    · have := sel_bad hr hφ ha hN ht (not_le.1 h)
      nlinarith [h2 y]
  refine le_trans ?_ h3
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right (sum_wt_le L hr hP T) (Real.exp_pos (-(N * ε))).le
  linarith

theorem exp_le_sZ {P : H →₀ ℝ} {y : H} (hy : b ≤ score L r P y) :
    Real.exp (N * (score L r P y - θ)) ≤ sZ L r φ N θ P := by
  have h1 : sW L r φ N θ P y = Real.exp (N * (score L r P y - θ)) := by
    rw [sW, hφ.one _ hy, one_mul]
  rw [← h1]
  have h2 : sW L r φ N θ P y ≤ ∑ᶠ y, sW L r φ N θ P y :=
    single_le_finsum y ((sW_LF hr hφ ha).finite P) fun z => sW_nonneg hr hφ ha P z
  unfold sZ; linarith

/-- [5, (4.13)] -/
theorem sel_A (hb : b ≤ 0.8) (hN : 0 ≤ N) {ε : ℝ} (hε : 0 < ε)
    (hm : (1 + (ballF L (4 * r)).card) * Real.exp (-(N * ε)) ≤ ε) {P : H →₀ ℝ} (hP : IsProb P)
    {T : Finset H} (hT : ∀ y, y ∉ T → sel L r φ N 0.8 P y = 0) :
    phi L r P - 3 * ε ≤ ∑ y ∈ T, sel L r φ N 0.8 P y * (score L r P y - 0.8) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have he := Real.exp_pos (-(N * ε))
  by_cases hq : qmax L r P ≤ 0.8 + ε
  · have h1 := sel_avg (L := L) (N := N) (θ := 0.8) (t := 0.8) (ε := ε) (c := -ε) hr hφ ha hN hP
      (by simpa using one_le_sZ hr hφ ha P) (fun y => score L r P y - 0.8)
      (fun y hy => by linarith) (fun y => by have := score_nonneg (L := L) (r := r) hP y; linarith) T
    have h2 := sum_sel_le (L := L) (N := N) (θ := 0.8) hr hφ ha P T
    have h3 : phi L r P ≤ ε := max_le hε.le (by linarith)
    nlinarith
  · push Not at hq
    obtain ⟨y₀, hy₀⟩ := exists_qmax (L := L) hr' P
    have hZ := exp_le_sZ (L := L) (N := N) (θ := 0.8) (y := y₀) hr hφ ha (by rw [hy₀]; linarith)
    rw [hy₀] at hZ
    have hq1 : qmax L r P ≤ 1 := by rw [← hy₀]; exact score_le_one hP _
    have h1 := sel_avg (L := L) (N := N) (θ := 0.8) (t := qmax L r P) (ε := ε)
      (c := qmax L r P - 0.8 - ε) hr hφ ha hN hP hZ (fun y => score L r P y - 0.8)
      (fun y hy => by linarith) (fun y => by have := score_nonneg (L := L) (r := r) hP y; linarith) T
    rw [sum_sel hr hφ ha hT] at h1
    have h3 : phi L r P = qmax L r P - 0.8 := max_eq_right (by linarith)
    have h4 : (sZ L r φ N 0.8 P)⁻¹ ≤ Real.exp (-(N * ε)) := by
      rw [Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos _) (le_trans (Real.exp_le_exp.2 ?_) hZ)
      nlinarith
    have h5 := inv_pos.2 (sZ_pos (L := L) (N := N) (θ := 0.8) hr hφ ha P)
    nlinarith

/-- [5, (4.14)] -/
theorem sel_D (hb : b ≤ 0.7) (hN : 0 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 1000)
    (hm : (1 + (ballF L (4 * r)).card) * Real.exp (-(N * ε)) ≤ ε) {P : H →₀ ℝ} (hP : IsProb P)
    (hq : 0.7 < qmax L r P)
    {T : Finset H} (hT : ∀ y, y ∉ T → sel L r φ N 0.66 P y = 0) (y : H) :
    score L r P y - 2 * ε ≤ ∑ z ∈ T, sel L r φ N 0.66 P z * min (score L r P z) (score L r P y) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have he := Real.exp_pos (-(N * ε))
  have h0 : 0 ≤ ∑ z ∈ T, sel L r φ N 0.66 P z * min (score L r P z) (score L r P y) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (sel_nonneg hr hφ ha P z)
      (le_min (score_nonneg hP _) (score_nonneg hP _))
  by_cases hy : score L r P y < ε
  · linarith
  push Not at hy
  obtain ⟨y₀, hy₀⟩ := exists_qmax (L := L) hr' P
  have hZ := exp_le_sZ (L := L) (N := N) (θ := 0.66) (y := y₀) hr hφ ha (by rw [hy₀]; linarith)
  rw [hy₀] at hZ
  have hyq := score_le_qmax (L := L) hr' P y
  have hy1 := score_le_one (L := L) (r := r) hP y
  have h1 := sel_avg (L := L) (N := N) (θ := 0.66) (t := qmax L r P) (ε := ε)
    (c := score L r P y - ε) hr hφ ha hN hP hZ (fun z => min (score L r P z) (score L r P y))
    (fun z hz => le_min (by linarith) (by linarith))
    (fun z => le_min (by have := score_nonneg (L := L) (r := r) hP z; linarith) (by linarith)) T
  rw [sum_sel hr hφ ha hT] at h1
  have h4 : (sZ L r φ N 0.66 P)⁻¹ ≤ Real.exp (-(N * ε)) := by
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) (le_trans (Real.exp_le_exp.2 ?_) hZ)
    exact mul_le_mul_of_nonneg_left (by linarith) hN
  have h5 := inv_pos.2 (sZ_pos (L := L) (N := N) (θ := 0.66) hr hφ ha P)
  nlinarith

/-! ### The Fisher bound -/

theorem Dd_sW (y h h' : H) (P : H →₀ ℝ) : Dd (jump h h') (fun P => sW L r φ N θ P y) P =
    dscore L r y h h' * ((deriv φ (score L r P y) + N * φ (score L r P y)) *
      Real.exp (N * (score L r P y - θ))) := by
  have h1 : ContDiff ℝ ∞ fun s => Real.exp (N * (s - θ)) := by fun_prop
  have h2 : ∀ s, deriv (fun s => Real.exp (N * (s - θ))) s = N * Real.exp (N * (s - θ)) := by
    intro s
    have : HasDerivAt (fun s => Real.exp (N * (s - θ))) (Real.exp (N * (s - θ)) * (N * 1)) s :=
      (((hasDerivAt_id s).sub_const θ).const_mul N).exp
    rw [this.deriv]; ring
  unfold sW
  rw [Dd_mul (Sm.comp hφ.smooth (Sm_score y)) (Sm.comp h1 (Sm_score y)),
    Dd_comp hφ.smooth (Sm_score y), Dd_comp h1 (Sm_score y), Dd_score, h2]
  ring

omit hr hφ ha in
private theorem fisher_term {c w w' Z Z' S : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w)
    (hZ : 0 < Z) (hS : 0 ≤ S) (hw' : w' ^ 2 ≤ w * c) (hZ' : Z' ^ 2 ≤ Z * S) :
    (w' * Z⁻¹ - w * (Z' * (Z⁻¹ * Z⁻¹))) ^ 2 / (w * Z⁻¹) ≤
      2 * c / Z + 2 * w * S / Z ^ 2 := by
    have hb0 : 0 ≤ 2 * c / Z + 2 * w * S / Z ^ 2 := by positivity
    rcases hw.eq_or_lt with h0 | h0
    · rw [← h0]; simpa [← h0] using hb0
    rw [div_le_iff₀ (by positivity)]
    have k1 : (w' * Z⁻¹ - w * (Z' * (Z⁻¹ * Z⁻¹))) ^ 2 ≤
        2 * (w' * Z⁻¹) ^ 2 + 2 * (w * (Z' * (Z⁻¹ * Z⁻¹))) ^ 2 := by
      nlinarith [sq_nonneg (w' * Z⁻¹ + w * (Z' * (Z⁻¹ * Z⁻¹)))]
    refine k1.trans ?_
    calc 2 * (w' * Z⁻¹) ^ 2 + 2 * (w * (Z' * (Z⁻¹ * Z⁻¹))) ^ 2
        = 2 * (w' ^ 2) * (Z⁻¹) ^ 2 + 2 * (w) ^ 2 * (Z' ^ 2) * (Z⁻¹) ^ 4 := by ring
      _ ≤ 2 * (w * c) * (Z⁻¹) ^ 2 + 2 * (w) ^ 2 * (Z * S) * (Z⁻¹) ^ 4 := by
          have := hw'
          gcongr
      _ = _ := by field_simp

set_option maxHeartbeats 1000000 in
/-- [5, (4.15)] -/
theorem sel_fisher {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ s, (deriv φ s) ^ 2 ≤ C * φ s) (hN : 0 ≤ N)
    {μ : ℝ} (hμ : Real.exp (N * (b - θ)) ≤ μ) (hμ1 : (ballF L (4 * r)).card * μ ≤ 1)
    {P : H →₀ ℝ} (hP : IsProb P) (h h' : H) (T : Finset H) :
    ∑ y ∈ T, (Dd (jump h h') (fun P => sel L r φ N θ P y) P) ^ 2 / sel L r φ N θ P y ≤
      8 * (C + N ^ 2) * ((L.len (h⁻¹ * h') : ℝ) / r) ^ 2 := by
  classical
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set d := (L.len (h⁻¹ * h') : ℝ) / r
  have hd : 0 ≤ d := by positivity
  have hμ0 : 0 ≤ μ := (Real.exp_pos _).le.trans hμ
  set J := jump h h'
  set w := fun y => sW L r φ N θ P y
  set w' := fun y => Dd J (fun P => sW L r φ N θ P y) P
  set Z := sZ L r φ N θ P
  have hZ : 1 ≤ Z := one_le_sZ hr hφ ha P
  have hZ0 : 0 < Z := by linarith
  have hw0 : ∀ y, 0 ≤ w y := fun y => sW_nonneg hr hφ ha P y
  set c := fun y => 2 * d ^ 2 * (C * (wt L r y P * μ) + N ^ 2 * w y)
  have hc0 : ∀ y, 0 ≤ c y := fun y => by
    have := wt_nonneg L r y P
    have := hw0 y
    positivity
  have hds : ∀ y, (dscore L r y h h') ^ 2 ≤ d ^ 2 := fun y => by
    refine sq_le_sq.2 ((abs_dscore_le hr' y h h').trans ?_)
    rw [abs_of_nonneg hd]
  have hw' : ∀ y, w' y ^ 2 ≤ w y * c y := by
    intro y
    have e1 : w' y = dscore L r y h h' * ((deriv φ (score L r P y) + N * φ (score L r P y)) *
      Real.exp (N * (score L r P y - θ))) := Dd_sW hr hφ ha y h h' P
    set s := score L r P y
    set E := Real.exp (N * (s - θ))
    have hE : 0 < E := Real.exp_pos _
    have hwE : w y = φ s * E := rfl
    have hφ0 := hφ.nonneg s
    have k1 : (deriv φ s) ^ 2 * E ≤ C * (wt L r y P * μ) * φ s := by
      by_cases hs : b < s
      · rw [hφ.deriv_zero hs]
        have := wt_nonneg L r y P
        have : 0 ≤ C * (wt L r y P * μ) * φ s := by positivity
        simpa using this
      · have k2 : E ≤ μ := le_trans (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (by linarith [not_lt.1 hs]) hN)) hμ
        by_cases hs' : 1 / 2 < s
        · have : wt L r y P = 1 := by simp only [wt]; exact ite_eq_left hs'
          rw [this, one_mul]
          calc (deriv φ s) ^ 2 * E ≤ (C * φ s) * μ :=
                mul_le_mul (hC s) k2 hE.le (mul_nonneg hC0 hφ0)
            _ = _ := by ring
        · have h1 : φ s = 0 := hφ.zero _ (by linarith [not_lt.1 hs'])
          have h2 := hC s
          rw [h1, mul_zero] at h2
          rw [h1, mul_zero, le_antisymm h2 (sq_nonneg _), zero_mul]
    have k3 : (deriv φ s + N * φ s) ^ 2 ≤ 2 * (deriv φ s) ^ 2 + 2 * (N * φ s) ^ 2 := by
      nlinarith [sq_nonneg (deriv φ s - N * φ s)]
    calc w' y ^ 2 = (dscore L r y h h') ^ 2 * ((deriv φ s + N * φ s) ^ 2 * E ^ 2) := by rw [e1]; ring
      _ ≤ d ^ 2 * ((2 * (deriv φ s) ^ 2 + 2 * (N * φ s) ^ 2) * E ^ 2) :=
          mul_le_mul (hds y) (mul_le_mul_of_nonneg_right k3 (sq_nonneg _)) (by positivity)
            (sq_nonneg _)
      _ = d ^ 2 * (2 * E * ((deriv φ s) ^ 2 * E) + 2 * N ^ 2 * (φ s * E) ^ 2) := by ring
      _ ≤ d ^ 2 * (2 * E * (C * (wt L r y P * μ) * φ s) + 2 * N ^ 2 * (φ s * E) ^ 2) := by gcongr
      _ = w y * c y := by simp only [c, hwE]; ring
  -- enlarge `T`
  obtain ⟨T₁, hT₁⟩ := sW_LF (L := L) (N := N) (θ := θ) hr hφ ha (P.support ∪ J.support)
  set T' := T ∪ T₁
  have hT'0 : ∀ y, y ∉ T' → ∀ Q : H →₀ ℝ, Q.support ⊆ P.support ∪ J.support →
      sW L r φ N θ Q y = 0 := fun y hy Q hQ => hT₁ Q hQ y fun h => hy (Finset.mem_union_right _ h)
  have hZe : Z = 1 + ∑ y ∈ T', w y :=
    sZ_eq hr hφ ha fun y hy => hT'0 y hy P Finset.subset_union_left
  have hsw : ∑ y ∈ T', w y ≤ Z := by rw [hZe]; linarith
  have hsw0 : 0 ≤ ∑ y ∈ T', w y := Finset.sum_nonneg fun y _ => hw0 y
  set S := ∑ y ∈ T', c y
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => hc0 y
  have hS : S ≤ 2 * d ^ 2 * ((C + N ^ 2) * Z) := by
    simp only [S, c]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul]
    have k1 : (∑ y ∈ T', wt L r y P) * μ ≤ Z :=
      ((mul_le_mul_of_nonneg_right (sum_wt_le L hr hP T') hμ0).trans hμ1).trans hZ
    have : C * ((∑ y ∈ T', wt L r y P) * μ) + N ^ 2 * ∑ y ∈ T', w y ≤ C * Z + N ^ 2 * Z := by gcongr
    rw [add_mul]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  set Z' := Dd J (sZ L r φ N θ) P
  have hZ' : Z' = ∑ y ∈ T', w' y := by
    have e1 : Z' = ∑ᶠ y, w' y := by
      have := Dd_add (Sm.const (H := H) 1)
        (Sm.finsum (sW_LF (L := L) (N := N) (θ := θ) hr hφ ha) (Sm_sW hr hφ ha)) J P
      rw [Dd_const, zero_add, Dd_finsum (sW_LF hr hφ ha) (Sm_sW hr hφ ha)] at this
      exact this
    rw [e1]
    apply finsum_eq_sum_of_support_subset
    intro y hy
    by_contra h1
    apply hy
    have : (fun t : ℝ => sW L r φ N θ (P + t • J) y) = fun _ => 0 := funext fun t =>
      hT'0 y h1 _ (Finsupp.support_add.trans
        (Finset.union_subset_union le_rfl Finsupp.support_smul))
    simp only [w', Dd, this, deriv_const]
  have hZ'2 : Z' ^ 2 ≤ Z * S := by
    rw [hZ']
    exact (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul T' (r := w') (f := w) (g := c) (fun y _ => hw0 y) (fun y _ => hc0 y)
      fun y _ => hw' y).trans (mul_le_mul_of_nonneg_right hsw hS0)
  have hterm : ∀ y, (Dd J (fun P => sel L r φ N θ P y) P) ^ 2 / sel L r φ N θ P y ≤
      2 * c y / Z + 2 * w y * S / Z ^ 2 := by
    intro y
    have e1 : Dd J (fun P => sel L r φ N θ P y) P = w' y * Z⁻¹ - w y * (Z' * (Z⁻¹ * Z⁻¹)) := by
      unfold sel
      rw [Dd_mul (Sm_sW hr hφ ha y) ((Sm_sZ hr hφ ha).inv fun P => (sZ_pos hr hφ ha P).ne'),
        Dd_inv (Sm_sZ hr hφ ha) fun P => (sZ_pos hr hφ ha P).ne']
      ring
    have e2 : sel L r φ N θ P y = w y * Z⁻¹ := rfl
    rw [e1, e2]
    exact fisher_term (hc0 y) (hw0 y) hZ0 hS0 (hw' y) hZ'2
  calc _ ≤ ∑ y ∈ T', (Dd J (fun P => sel L r φ N θ P y) P) ^ 2 / sel L r φ N θ P y :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun y _ _ =>
          div_nonneg (sq_nonneg _) (sel_nonneg hr hφ ha P y)
    _ ≤ ∑ y ∈ T', (2 * c y / Z + 2 * w y * S / Z ^ 2) := Finset.sum_le_sum fun y _ => hterm y
    _ = 2 * S / Z + 2 * (∑ y ∈ T', w y) * S / Z ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
          ← Finset.sum_mul, ← Finset.mul_sum _ w]
    _ ≤ 2 * S / Z + 2 * Z * S / Z ^ 2 := by gcongr
    _ = 4 * S / Z := by field_simp; ring
    _ ≤ 4 * (2 * d ^ 2 * ((C + N ^ 2) * Z)) / Z := by gcongr
    _ = _ := by field_simp; ring

end

/-! ### Higher derivatives -/

/-- The weight controlling the derivatives of the selector. -/
def selρ (L : WordLen H) (r : ℝ) (φ : ℝ → ℝ) (N θ : ℝ) (P : H →₀ ℝ) (y : H) : ℝ :=
  wt L r y P * Real.exp (N * (score L r P y - θ)) * (sZ L r φ N θ P)⁻¹

theorem iteratedDeriv_expW (N θ : ℝ) (k : ℕ) :
    iteratedDeriv k (fun s => Real.exp (N * (s - θ))) = fun s => N ^ k * Real.exp (N * (s - θ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have : HasDerivAt (fun s => N ^ k * Real.exp (N * (s - θ)))
        (N ^ k * (Real.exp (N * (s - θ)) * (N * 1))) s :=
      ((((hasDerivAt_id s).sub_const θ).const_mul N).exp).const_mul _
    rw [this.deriv]; ring

/-- Exponentials of functionals with constant derivatives. -/
theorem Db.expLin {E : (H →₀ ℝ) → ℝ} (hE : Sm E) (c : H → H → ℝ) (hc : ∀ h h', |c h h'| ≤ 1)
    (hD : ∀ h h' P, Dd (jump h h') E P = c h h') {N B : ℝ} (hB : 1 ≤ B) (hN : |N| ≤ B) (θ : ℝ)
    (n : ℕ) : Db n (B ^ n) (fun P => Real.exp (N * (E P - θ))) fun P => Real.exp (N * (E P - θ)) := by
  refine Db.comp_lin (φ := fun s => Real.exp (N * (s - θ))) hE c hc hD (by fun_prop) ?_
  intro k hk P _
  rw [iteratedDeriv_expW, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact (pow_le_pow_left₀ (abs_nonneg _) hN k).trans (pow_le_pow_right₀ hB hk)

theorem sel_db (L : WordLen H) {r : ℕ} (hr : 1 ≤ r) {φ : ℝ → ℝ} {a b θ : ℝ} (hφ : Cut φ a b)
    (ha : 1 / 2 < a) (hb : b ≤ θ) (n : ℕ) : ∃ (K : ℝ) (k : ℕ), 0 ≤ K ∧ ∀ B N : ℝ, 1 ≤ B → 0 ≤ N →
      N ≤ B → ∀ y, Db n (K * B ^ k) (fun P => selρ L r φ N θ P y) fun P => sel L r φ N θ P y := by
  obtain ⟨K₀, hK₀, h₀⟩ := hφ.db (H := H) ha n
  obtain ⟨K₁, k₁, hK₁, h₁⟩ := Db.inv (H := H) n
  set m := ((ballF L (4 * r)).card : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  set K₂ : ℝ := 1 + 2 ^ n * K₀ * (1 + m)
  have hK₂ : 1 ≤ K₂ := by
    have : 0 ≤ 2 ^ n * K₀ * (1 + m) := by positivity
    simp only [K₂]; linarith
  refine ⟨2 ^ n * (2 ^ n * K₀ * (K₁ * K₂ ^ k₁)), n + n * k₁, by positivity, fun B N hB hN hNB y => ?_⟩
  have hZ0 := fun P => sZ_pos (L := L) (N := N) (θ := θ) hr hφ ha P
  have hw : ∀ y, Db n (2 ^ n * (K₀ * B ^ n))
      (fun P => wt L r y P * Real.exp (N * (score L r P y - θ))) fun P => sW L r φ N θ P y := fun y =>
    Db.mul (by linarith) (by positivity) (fun P _ => wt_nonneg L r y P) (fun P _ => (Real.exp_pos _).le)
      (Sm.comp hφ.smooth (Sm_score y))
      (Sm.comp (φ := fun s => Real.exp (N * (s - θ))) (by fun_prop) (Sm_score y)) (h₀ L r y)
      (Db.expLin (Sm_score y) (dscore L r y) (abs_dscore_le_one y) (Dd_score y) hB
        (by rwa [abs_of_nonneg hN]) θ n)
  have hfin : ∀ P, IsProb P → (Function.support fun y =>
      wt L r y P * Real.exp (N * (score L r P y - θ))).Finite := fun P hP =>
    (wt_finite L hr hP).subset fun y hy h => hy (by simp only at h ⊢; rw [h, zero_mul])
  have hle : ∀ P, IsProb P → ∑ᶠ y, wt L r y P * Real.exp (N * (score L r P y - θ)) ≤
      (1 + m) * sZ L r φ N θ P := by
    intro P hP
    classical
    obtain ⟨T, hT⟩ := sW_LF (L := L) (N := N) (θ := θ) hr hφ ha P.support
    set T' := T ∪ (hfin P hP).toFinset
    rw [finsum_eq_sum_of_support_subset (s := T') _ (fun y hy => by
      simp only [T', Finset.coe_union, Set.Finite.coe_toFinset]; right; exact hy)]
    have e1 : sZ L r φ N θ P = 1 + ∑ y ∈ T', sW L r φ N θ P y := sZ_eq hr hφ ha fun y hy =>
      hT P subset_rfl y fun h => hy (Finset.mem_union_left _ h)
    have e2 : ∑ y ∈ T', wt L r y P * Real.exp (N * (score L r P y - θ)) ≤
        ∑ y ∈ T', (sW L r φ N θ P y + wt L r y P) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have hw0 := sW_nonneg (L := L) (N := N) (θ := θ) hr hφ ha P y
      by_cases h1 : 1 / 2 < score L r P y
      · have : wt L r y P = 1 := by simp only [wt]; exact ite_eq_left h1
        rw [this, one_mul]
        by_cases h2 : b ≤ score L r P y
        · have : sW L r φ N θ P y = Real.exp (N * (score L r P y - θ)) := by
            rw [sW, hφ.one _ h2, one_mul]
          linarith
        · have : Real.exp (N * (score L r P y - θ)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact mul_nonpos_of_nonneg_of_nonpos hN (by linarith [not_le.1 h2])
          linarith
      · have : wt L r y P = 0 := by simp only [wt]; exact ite_eq_right h1
        rw [this, zero_mul, add_zero]; exact hw0
    rw [Finset.sum_add_distrib] at e2
    have e3 := sum_wt_le L hr hP T'
    have e4 := one_le_sZ (L := L) (N := N) (θ := θ) hr hφ ha P
    have e5 : m * 1 ≤ m * sZ L r φ N θ P := mul_le_mul_of_nonneg_left e4 hm
    linarith
  have hBn : 1 ≤ B ^ n := one_le_pow₀ hB
  have hZD : Db n (K₂ * B ^ n) (sZ L r φ N θ) (sZ L r φ N θ) := by
    have e1 := (Db.finsum hfin (sW_LF (L := L) hr hφ ha) (Sm_sW hr hφ ha) hw).weaken
      (B' := 2 ^ n * (K₀ * B ^ n) * (1 + m)) (g' := sZ L r φ N θ) fun P hP => by
        rw [mul_assoc (2 ^ n * (K₀ * B ^ n))]
        exact mul_le_mul_of_nonneg_left (hle P hP) (by positivity)
    have e2 := Db.add (Sm.const (H := H) 1) (Sm.finsum (sW_LF (L := L) hr hφ ha) (Sm_sW hr hφ ha))
      (Db.constFun (c := 1) (B := 1) (g := sZ L r φ N θ) (fun P _ => by
        rw [abs_one, one_mul]; exact one_le_sZ hr hφ ha P) n) e1
    refine Db.mono_const (fun P _ => (hZ0 P).le) ?_ e2
    simp only [K₂]
    nlinarith
  have hi := h₁ (K₂ * B ^ n) (sZ L r φ N θ) (one_le_mul_of_one_le_of_one_le hK₂ hBn)
    (Sm_sZ hr hφ ha) hZ0 hZD
  have := Db.mul (by positivity) (by positivity)
    (fun P _ => mul_nonneg (wt_nonneg L r y P) (Real.exp_pos _).le)
    (fun P _ => (inv_pos.2 (hZ0 P)).le) (Sm_sW hr hφ ha y)
    ((Sm_sZ hr hφ ha).inv fun P => (hZ0 P).ne') (hw y) hi
  refine Db.mono_const (fun P _ => mul_nonneg (mul_nonneg (wt_nonneg L r y P) (Real.exp_pos _).le)
    (inv_pos.2 (hZ0 P)).le) (le_of_eq ?_) this
  rw [mul_pow, ← pow_mul, pow_add]; ring

theorem selρ_nonneg (L : WordLen H) {r : ℕ} (hr : 1 ≤ r) {φ : ℝ → ℝ} {a b N θ : ℝ} (hφ : Cut φ a b)
    (ha : 1 / 2 < a) (P : H →₀ ℝ) (y : H) : 0 ≤ selρ L r φ N θ P y :=
  mul_nonneg (mul_nonneg (wt_nonneg L r y P) (Real.exp_pos _).le) (inv_pos.2 (sZ_pos hr hφ ha P)).le

theorem selρ_eq_zero (L : WordLen H) {r : ℝ} {φ : ℝ → ℝ} {N θ : ℝ} {P : H →₀ ℝ} {y : H}
    (h : wt L r y P = 0) : selρ L r φ N θ P y = 0 := by simp [selρ, h]

theorem sum_selρ_le (L : WordLen H) {r : ℕ} (hr : 1 ≤ r) {φ : ℝ → ℝ} {a b N θ : ℝ} (hφ : Cut φ a b)
    (ha : 1 / 2 < a) (hb : b ≤ θ) (hN : 0 ≤ N) {P : H →₀ ℝ} (hP : IsProb P) (T : Finset H) :
    ∑ y ∈ T, selρ L r φ N θ P y ≤ 1 + (ballF L (4 * r)).card := by
  classical
  have hZ := sZ_pos (L := L) (N := N) (θ := θ) hr hφ ha P
  have hZ1 := one_le_sZ (L := L) (N := N) (θ := θ) hr hφ ha P
  have h1 : ∀ y, selρ L r φ N θ P y ≤ sel L r φ N θ P y + wt L r y P := by
    intro y
    have h0 := sel_nonneg (L := L) (N := N) (θ := θ) hr hφ ha P y
    by_cases h1 : 1 / 2 < score L r P y
    · have : wt L r y P = 1 := by simp only [wt]; exact ite_eq_left h1
      rw [selρ, this, one_mul]
      by_cases h2 : b ≤ score L r P y
      · have : sel L r φ N θ P y = Real.exp (N * (score L r P y - θ)) * (sZ L r φ N θ P)⁻¹ := by
          rw [sel, sW, hφ.one _ h2, one_mul]
        linarith
      · have : Real.exp (N * (score L r P y - θ)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonneg_of_nonpos hN (by linarith [not_le.1 h2])
        have h3 : (sZ L r φ N θ P)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ1
        have : Real.exp (N * (score L r P y - θ)) * (sZ L r φ N θ P)⁻¹ ≤ 1 * 1 :=
          mul_le_mul this h3 (inv_pos.2 hZ).le zero_le_one
        linarith
    · have : wt L r y P = 0 := by simp only [wt]; exact ite_eq_right h1
      rw [selρ_eq_zero L this, this, add_zero]; exact h0
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (sum_sel_le hr hφ ha P T) (sum_wt_le L hr hP T)

end Bost.An
