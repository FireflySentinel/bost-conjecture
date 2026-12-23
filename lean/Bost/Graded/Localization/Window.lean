module

public import Bost.Graded.Localization.Step
public import Bost.Loc.Control

@[expose] public section

open scoped Matrix.Norms.Operator unitInterval
noncomputable section

namespace Bost.GradedLoc

open Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] {G R₀ : Type*} [Group G]
    [NormedRing R₀] [NormedAlgebra 𝕜 R₀] [CompleteSpace R₀] [NormOneClass R₀]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℕ}
    {m n : ℕ} {L C B δ e : ℝ} {t : ℕ → ℝ}

def refMat (ι G 𝕜 R₀ : Type*) [Group G] [RCLike 𝕜] [NormedRing R₀]
    [NormedAlgebra 𝕜 R₀] [CompleteSpace R₀] [DecidableEq ι] (c : ℕ) :
    Matrix (ι × Fin 2 × Fin c) (ι × Fin 2 × Fin c) (Ell1 G R₀) :=
  skron 1 (cp (𝕜 := 𝕜) (c := c) !![1, 0; 0, 0])

def localized (m : ℕ) (L : ℝ) (t : ℕ → ℝ) (n : ℕ) (l : ι → EFin G)
    (q : Matrix ι ι (Ell1 G R₀)) (y y' : Matrix (Fin c) (Fin c) 𝕜) :=
  let A := clB (dmul (𝕜 := 𝕜) (fun i => χ m L t n (l i)) q) y y'
  A - dmul (𝕜 := 𝕜) (fun x => outside m L t n (l x.1)) (A - refMat ι G 𝕜 R₀ c)

omit [NormOneClass R₀] in
theorem localized_supp {l : ι → EFin G} {e : ℝ} (he : 0 ≤ e)
    {q : Matrix ι ι (Ell1 G R₀)} (hs : Supp (rel m L t n l e) q)
    (y y' : Matrix (Fin c) (Fin c) 𝕜) :
    Supp (rel m L t (n+1) (fun x => l x.1) (9*e)) (localized m L t n l q y y') := by
  intro x z g h
  let A := clB (dmul (𝕜 := 𝕜) (fun i => χ m L t n (l i)) q) y y'
  let D := refMat ι G 𝕜 R₀ c
  have hd : D x z g ≠ 0 → rel m L t (n+1) l (9*e) x.1 g z.1 := by
    intro hg
    obtain ⟨h1,rfl⟩ := one_path (skron_path (A := (1 : Matrix ι ι (Ell1 G R₀)))
      (e := cp (𝕜 := 𝕜) (c := c) !![1,0;0,0]) hg)
    exact h1 ▸ (rel_family m L t (n+1) l).refl _ _ (by positivity)
  by_cases hD : D x z g = 0
  · have hA : A x z g ≠ 0 := by
      intro ha
      apply h
      change (A - dmul (𝕜 := 𝕜) _ (A - D)) x z g = 0
      rw [Matrix.sub_apply, Ell1.sub_apply, dmul, Ell1.smul_apply, Matrix.sub_apply, Ell1.sub_apply,
        ha, hD, sub_zero, smul_zero, sub_zero]
    have hr := prodF_path (rel_family m L t n l) he (hs.dmul (𝕜 := 𝕜) (fun i => χ m L t n (l i))) (clList y y') hA
    rw [length_clList] at hr
    change rel m L t n l (9*e) x.1 g z.1 at hr
    refine ⟨hr.1, hr.2.imp_right fun ha k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
    · exact ha k hk
    · by_contra! hb
      have ho : outside m L t k (l x.1) = 1 := ramp_of_ge (by linarith)
      apply h
      change (A - dmul (𝕜 := 𝕜) (fun u => outside m L t k (l u.1)) (A - D)) x z g = 0
      rw [Matrix.sub_apply, dmul, ho, RCLike.ofReal_one, one_smul, Matrix.sub_apply, sub_sub_cancel, hD]
  · exact hd hD

theorem localized_near {l : ι → EFin G} {e δ C Λ : ℝ}
    (hL : 0 ≤ L) (hsmall : L * (9 * e) ≤ 1/2)
    (he : 0 ≤ e) (hC : 1 ≤ C) (hΛ : 1 ≤ Λ)
    {q q' : Matrix ι ι (Ell1 G R₀)} (hq : q * q = q) (hqΛ : ‖q‖ ≤ Λ) (hqΛ' : ‖q'‖ ≤ Λ)
    (hqq : ‖q - q'‖ ≤ δ) (hs : Supp (rel m L t n l e) q') {y y' : Matrix (Fin c) (Fin c) 𝕜}
    (hy1 : (1 + y) * (1 + y') = 1) (hy2 : (1 + y') * (1 + y) = 1)
    (hl : ∀ s ∈ clList y y', ‖s.1‖ ≤ C ∧ ‖s.2‖ ≤ C) :
    ‖clB (dmul (𝕜 := 𝕜) (fun i => χ m L t n (l i)) q) y y' - localized m L t n l q' y y'‖ ≤
      18 * (2 * C * Λ) ^ 9 * δ := by
  let w := fun i => χ m L t n (l i)
  let u := fun x : ι × Fin 2 × Fin c => outside m L t n (l x.1)
  have h0 : ∀ i, 0 ≤ w i := fun _ => ramp_nonneg _
  have h1 : ∀ i, w i ≤ 1 := fun _ => ramp_le_one _
  have hR := rel_family m L t n l
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hqq
  have hlip : ∀ B B' : Matrix ι ι (Ell1 G R₀), ‖B‖ ≤ Λ → ‖B'‖ ≤ Λ → ‖B - B'‖ ≤ δ →
      ‖clB B y y' - clB B' y y'‖ ≤ 9 * (2 * C * Λ) ^ 9 * δ := by
    intro B B' hB hB' hBB
    have := norm_prodF_sub_le hC hΛ hB hB' (clList y y') hl
    rw [length_clList] at this
    refine this.trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left hBB (by positivity)
  have hA := hlip (dmul (𝕜 := 𝕜) w q) (dmul (𝕜 := 𝕜) w q') ((norm_dmul_le (𝕜 := 𝕜) h0 h1 q).trans hqΛ)
    ((norm_dmul_le (𝕜 := 𝕜) h0 h1 q').trans hqΛ') (by rw [dmul_sub]; exact (norm_dmul_le (𝕜 := 𝕜) h0 h1 _).trans hqq)
  let A := clB (dmul (𝕜 := 𝕜) w q') y y'
  have htail : ‖dmul (𝕜 := 𝕜) u (A - refMat ι G 𝕜 R₀ c)‖ ≤ 9 * (2 * C * Λ)^9 * δ := by
    refine Ell1.matrix_norm_le (by positivity) fun x => ?_
    by_cases hx : |L * gap m n (l x.1) - t n| ≤ 1
    · have hz : u x = 0 := ramp_of_le (by linarith)
      simp only [dmul, hz, RCLike.ofReal_zero, zero_smul, norm_zero, Finset.sum_const_zero]
      positivity
    · have h3 : w x.1 = 0 ∨ w x.1 = 1 :=
        (inactive (y := l x.1) hL (by simp) hx).1
      have h4 (g : G) (j : ι) (hh : rel m L t n l (9*e) x.1 g j) : w j = w x.1 := by
        have ht := (inactive hL ((mul_le_mul_of_nonneg_left hh.1 hL).trans hsmall) hx).2
        simpa only [χ, gap_smul, w] using ht
      have h5 : clB (dmul (𝕜 := 𝕜) w q') y y' x = clB ((w x.1 : 𝕜) • q') y y' x := by
        have := prodF_row_congr hR he hs (χ := w) (c := w x.1) x (clList y y') 0 le_rfl 1
          (fun y g hg => by
            obtain ⟨rfl, rfl⟩ := one_path hg
            exact hR.refl _ _ le_rfl)
          (fun g j hg => h4 g j (by rw [length_clList] at hg; push_cast at hg; rwa [zero_add] at hg))
        rwa [one_mul, one_mul] at this
      have hn : ∀ B : Matrix ι ι (Ell1 G R₀), ‖(w x.1 : 𝕜) • B‖ ≤ ‖B‖ := fun B => by
        rw [← dmul_const]; exact norm_dmul_le (𝕜 := 𝕜) (fun _ => h0 _) (fun _ => h1 _) B
      have hB := hlip ((w x.1 : 𝕜) • q') ((w x.1 : 𝕜) • q) ((hn _).trans hqΛ') ((hn _).trans hqΛ)
        (by rw [← smul_sub]; exact (hn _).trans (by rw [norm_sub_rev]; exact hqq))
      apply le_trans _ ((Ell1.matrix_row_sum_le _ x).trans hB)
      refine Finset.sum_le_sum fun z _ => ?_
      rw [dmul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (show 0 ≤ u x from ramp_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (show u x ≤ 1 from ramp_le_one _)).trans ?_
      rw [clB_const hq h3 hy1 hy2, Matrix.sub_apply, Matrix.sub_apply]
      unfold A refMat
      rw [h5]
  change ‖clB (dmul (𝕜 := 𝕜) w q) y y' - (A - dmul (𝕜 := 𝕜) u (A - refMat ι G 𝕜 R₀ c))‖ ≤ _
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  unfold A at *
  linarith

variable [BottData 𝕜] {Z : Type*} [TopologicalSpace Z]

omit [BottData 𝕜] [Fintype ι] [DecidableEq ι] [NormOneClass R₀] in
theorem continuous_dmul {w : Z → ι → ℝ} {p : Z → Matrix ι ι (Ell1 G R₀)}
    (hw : ∀ i, Continuous fun z => w z i) (hp : Continuous p) :
    Continuous fun z => dmul (𝕜 := 𝕜) (w z) (p z) :=
  continuous_matrix fun i j => by
    have hc : Continuous fun z => (w z i : 𝕜) := RCLike.continuous_ofReal.comp (hw i)
    exact hc.smul (hp.matrix_elem i j)

omit [NormOneClass R₀] in
omit [BottData 𝕜] in
theorem continuous_clB {p : Z → Matrix ι ι (Ell1 G R₀)} {c : ℕ}
    {y y' : Z → Matrix (Fin c) (Fin c) 𝕜}
    (hp : Continuous p) (hy : Continuous y) (hy' : Continuous y') :
    Continuous fun z => clB (p z) (y z) (y' z) := by
  have hc (v : Z → Matrix (Fin c) (Fin c) 𝕜) (hv : Continuous v) :
      Continuous fun z => 1 + skron (p z) (v z) :=
    continuous_const.add (continuous_matrix fun i j =>
      (hv.matrix_elem i.2 j.2).smul (hp.matrix_elem i.1 j.1))
  have hh := (hc y hy).clutch (hc y' hy')
  simp_rw [clB_eq_psi]
  exact continuous_matrix fun i j =>
    (hh.matrix_elem i.2.1 j.2.1).matrix_elem (i.1, i.2.2) (j.1, j.2.2)

def exactStep (m n : ℕ) (L : ℝ) (l : ι → EFin G) (q : Matrix ι ι (Ell1 G R₀)) (r : BR 𝕜) :=
  clB (dmul (𝕜 := 𝕜) (fun i => ramp (L * gap m n (l i) - r.2)) q)
    (BottData.Y r.1 - 1) (BottData.Y' r.1 - 1)

def approxStep (m n : ℕ) (L : ℝ) (l : ι → EFin G) (q : Matrix ι ι (Ell1 G R₀)) (r : BR 𝕜) :=
  localized m L (fun _ => r.2) n l q (BottData.Y r.1 - 1) (BottData.Y' r.1 - 1)

theorem continuous_exactStep (m n : ℕ) {L : Z → ℝ} {l : Z → ι → EFin G}
    {q : Z → Matrix ι ι (Ell1 G R₀)} {r : Z → BR 𝕜}
    (hL : Continuous L) (hl : ∀ i, Continuous fun z => l z i)
    (hq : Continuous q) (hr : Continuous r) :
    Continuous fun z => exactStep m n (L z) (l z) (q z) (r z) :=
  continuous_clB (continuous_dmul (fun i =>
    continuous_ramp.comp ((hL.mul (continuous_gap (hl i) m n)).sub hr.snd)) hq)
    ((BottData.cont_Y.comp hr.fst).sub continuous_const)
    ((BottData.cont_Y'.comp hr.fst).sub continuous_const)

theorem continuous_approxStep (m n : ℕ) {L : Z → ℝ} {l : Z → ι → EFin G}
    {q : Z → Matrix ι ι (Ell1 G R₀)} {r : Z → BR 𝕜}
    (hL : Continuous L) (hl : ∀ i, Continuous fun z => l z i)
    (hq : Continuous q) (hr : Continuous r) :
    Continuous fun z => approxStep m n (L z) (l z) (q z) (r z) := by
  have he := continuous_exactStep m n hL hl hq hr
  exact he.sub (continuous_dmul (fun x => continuous_ramp.comp
    (((hL.mul (continuous_gap (hl x.1) m n)).sub hr.snd).abs.sub continuous_const))
    (he.sub continuous_const))

def bottMat (q : Matrix ι ι (Ell1 G R₀)) (r : BR 𝕜) :=
  skron q (bottE 𝕜 r) + skron (1 - q) (bottE0 𝕜)

section BottSteps

variable (m n : ℕ) (L : ℝ) (l : ι → EFin G) (q : Matrix ι ι (Ell1 G R₀)) (r : BR 𝕜)

omit [NormOneClass R₀] in
theorem exactStep_idem : exactStep m n L l q r * exactStep m n L l q r =
    exactStep m n L l q r := clB_idem _ _ _

omit [NormOneClass R₀] in
theorem exactStep_zero (hq : q * q = q) :
    exactStep m n 0 l q r = bottMat q r := by
  simp only [exactStep, zero_mul, zero_sub, dmul_const]
  exact clB_smul hq _ _ _

omit [NormOneClass R₀] in
theorem exactStep_ctrl {X : Type*} [MulAction G X] {u : ι → X} (hq : Ctrl u q) :
    Ctrl (fun x => u x.1) (exactStep m n L l q r) := by
  let R := fun (_ : ℝ) i (g : G) j => u i = g • u j
  have hR : RelF R := by
    constructor
    · intro e i _; simp [R]
    · intro e e' i j k g h _ _ ha hb
      unfold R at *
      rw [ha, hb, mul_smul]
  have hs : Supp (R 0) q := hq
  intro x z g h
  exact prodF_path hR (e := 0) le_rfl
    (hs.dmul (𝕜 := 𝕜) (fun i => ramp (L * gap m n (l i) - r.2)))
    (clList (BottData.Y r.1 - 1) (BottData.Y' r.1 - 1)) h

omit [NormOneClass R₀] in
theorem exactStep_large (hL : 0 ≤ L) (hq : q * q = q)
    (h : 2 + L * winW m ≤ ‖r‖) :
    exactStep m n L l q r = refMat ι G 𝕜 R₀ (BottData.c 𝕜) := by
  have h0 := mul_nonneg hL (winW_pos m).le
  rw [Prod.norm_def, le_max_iff] at h
  unfold exactStep
  rcases h with h | h
  · rw [BottData.one_of_large _ (by linarith), BottData.one_of_large' _ (by linarith),
      sub_self, clB_zero]
    rfl
  rw [Real.norm_eq_abs, le_abs] at h
  have hχ : ∃ b : ℝ, (b = 0 ∨ b = 1) ∧
      (fun i => ramp (L * gap m n (l i) - r.2)) = (fun _ => b) := by
    rcases h with h | h
    · exact ⟨0, Or.inl rfl, funext fun i =>
        ramp_of_le (by linarith [mul_le_mul_of_nonneg_left (gap_le m n (l i)) hL])⟩
    · exact ⟨1, Or.inr rfl, funext fun i =>
        ramp_of_ge (by linarith [mul_nonneg hL (gap_nonneg m n (l i))])⟩
  obtain ⟨b,hb,he⟩ := hχ
  rw [he, dmul_const]
  exact clB_const hq hb (by simpa using BottData.mul_Y' (𝕜 := 𝕜) r.1)
    (by simpa using BottData.Y'_mul (𝕜 := 𝕜) r.1)

omit [NormOneClass R₀] in
theorem approxStep_large (hL : 0 ≤ L) (h : 2 + L * winW m ≤ ‖r‖) :
    approxStep m n L l q r = refMat ι G 𝕜 R₀ (BottData.c 𝕜) := by
  have h0 := mul_nonneg hL (winW_pos m).le
  rw [Prod.norm_def, le_max_iff] at h
  unfold approxStep localized
  dsimp only
  rcases h with h | h
  · rw [BottData.one_of_large _ (by linarith), BottData.one_of_large' _ (by linarith),
      sub_self, clB_zero]
    unfold refMat
    rw [sub_self, show ∀ f : ι × BI 𝕜 → ℝ,
      dmul (𝕜 := 𝕜) f (0 : Matrix (ι × BI 𝕜) (ι × BI 𝕜) (Ell1 G R₀)) = 0 from
        fun _ => Matrix.ext fun i j => smul_zero _, sub_zero]
  rw [Real.norm_eq_abs, le_abs] at h
  have hu : (fun i : ι × BI 𝕜 => outside m L (fun _ => r.2) n (l i.1)) = fun _ => 1 := by
    funext i
    apply ramp_of_ge
    rw [le_sub_iff_add_le, le_abs]
    rcases h with h | h
    · right; linarith [mul_le_mul_of_nonneg_left (gap_le m n (l i.1)) hL]
    · left; linarith [mul_nonneg hL (gap_nonneg m n (l i.1))]
  rw [hu, dmul_const, RCLike.ofReal_one, one_smul, sub_sub_cancel]

end BottSteps

theorem approxStep_ctrl (m n : ℕ) (L : ℝ) (l : ι → EFin G)
    (q : Matrix ι ι (Ell1 G R₀)) (r : BR 𝕜) {X : Type*} [MulAction G X] {u : ι → X} (hq : Ctrl u q) :
    Ctrl (fun x => u x.1) (approxStep m n L l q r) := by
  have h := exactStep_ctrl m n L l q r hq
  have hd : Ctrl (fun x => u x.1) (refMat ι G 𝕜 R₀ (BottData.c 𝕜)) := (Ctrl.one u).skron _
  have hsub : Supp (fun i g j => u i.1 = g • u j.1)
      (exactStep m n L l q r - refMat ι G 𝕜 R₀ (BottData.c 𝕜)) := h.sub hd
  exact h.sub (hsub.dmul (𝕜 := 𝕜) (fun x => outside m L (fun _ => r.2) n (l x.1)))

omit [BottData 𝕜] [Fintype ι] [DecidableEq ι] [NormOneClass R₀] [CompleteSpace R₀] in
theorem extend_supp {t : ℕ → ℝ} {l : ι → EFin G} {q : Matrix ι ι (Ell1 G R₀)}
    (h : Supp (rel m (shift m) t n l e) q) (r : ℝ) :
    Supp (rel m (shift m) (Loc.extendTime n t r) n l e) q := by
  intro i j g hg
  obtain ⟨hd,h'⟩ := h i j g hg
  exact ⟨hd, h'.imp_right fun ha k hk => by
    rw [Loc.extendTime, ite_eq_right hk.ne]; exact ha k hk⟩

structure Close (B δ : ℝ) (q q' : Matrix ι ι (Ell1 G R₀)) : Prop where
  idem : q * q = q
  norm : ‖q‖ ≤ B
  norm' : ‖q'‖ ≤ B
  near : ‖q - q'‖ ≤ B * δ

theorem Close.step {l : ι → EFin G} {q q' : Matrix ι ι (Ell1 G R₀)}
    (hc : Close B δ q q') (hC : Uniform 𝕜 C) (hB : 32 ≤ B) (hCB : C ≤ B)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hL : 0 ≤ L) (he : 0 ≤ e) (hs : L * (9*e) ≤ 1/2) (hr : Supp (rel m L t n l e) q')
    (r : BR 𝕜) (ht : r.2 = t n) :
    Close (B^30) δ (exactStep m n L l q r) (approxStep m n L l q' r) := by
  have hb : 1 ≤ B := by linarith
  have h1 := hC.1
  have h2 := hC.2 r.1
  have h3 : (2*C*B)^9 ≤ B^27 := by
    rw [show 27 = 3 * 9 by decide, pow_mul]
    have : 2*C*B ≤ B^3 := by
      rw [pow_succ, pow_two]
      gcongr; linarith
    gcongr
  have h4 : 18 * (2*C*B)^9 * B ≤ B^29 := by
    calc
      _ ≤ B * B^27 * B := by gcongr; linarith
      _ = _ := by ring
  have h5 : ‖exactStep m n L l q r‖ ≤ B^27 := by
    refine le_trans (norm_prodF_le h1 hb
      ((norm_dmul_le (𝕜 := 𝕜) (χ := fun i => ramp (L * gap m n (l i) - r.2))
        (fun _ => ramp_nonneg _) (fun _ => ramp_le_one _) q).trans hc.norm) _ h2) ?_
    rwa [length_clList]
  have h6 : ‖exactStep m n L l q r - approxStep m n L l q' r‖ ≤ B^29 * δ := by
    have h := localized_near hL hs he h1 hb hc.idem hc.norm hc.norm' hc.near hr
      (y := BottData.Y r.1 - 1) (y' := BottData.Y' r.1 - 1)
      (by simpa using BottData.mul_Y' r.1) (by simpa using BottData.Y'_mul r.1) h2
    unfold localized χ outside at h
    rw [← ht, ← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right h4 hδ)
  refine ⟨exactStep_idem _ _ _ _ _ _, h5.trans (pow_le_pow_right₀ hb (by decide)), ?_,
    h6.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by decide)) hδ)⟩
  have h7 : B^29 * δ ≤ B^29 := mul_le_of_le_one_right (by positivity) hδ'
  have h8 : B^27 ≤ B^29 := pow_le_pow_right₀ hb (by decide)
  rw [norm_sub_rev] at h6
  refine (norm_le_norm_sub_add _ _).trans (add_le_add h6 h5 |>.trans ?_)
  rw [pow_succ B 29]
  nlinarith [mul_nonneg (show 0 ≤ B^29 by positivity) (show 0 ≤ B-2 by linarith)]

omit [BottData 𝕜] [NormOneClass R₀] in
theorem Close.segment {q q' : Matrix ι ι (Ell1 G R₀)} (hc : Close B δ q q')
    (hB : 32 ≤ B) (hδ : 0 ≤ δ) (hsmall : B^3 * δ ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    4 * ‖(q + ((s : ℝ) : 𝕜) • (q' - q)) - (q + ((s : ℝ) : 𝕜) • (q' - q)) * (q + ((s : ℝ) : 𝕜) • (q' - q))‖ < 1 := by
  have h1 : 1 ≤ B := by linarith
  have h2 : δ ≤ 1 := (le_mul_of_one_le_left hδ (one_le_pow₀ h1)).trans hsmall
  have hd : ‖q' - q‖ ≤ B*δ := by rw [norm_sub_rev]; exact hc.near
  have hd' := hd.trans (mul_le_of_le_one_right (by linarith : 0 ≤ B) h2)
  let := NormedAlgebra.restrictScalars ℝ 𝕜 (Matrix ι ι (Ell1 G R₀))
  have ht := norm_segment_le (p' := q') hc.idem hs hs'
  change ‖(q + ((s : ℝ) : 𝕜) • (q' - q)) - (q + ((s : ℝ) : 𝕜) • (q' - q)) *
      (q + ((s : ℝ) : 𝕜) • (q' - q))‖ ≤ _ at ht
  calc
    _ ≤ 4 * (‖q' - q‖ * (1 + 2*‖q‖ + ‖q' - q‖)) :=
      mul_le_mul_of_nonneg_left ht (by norm_num)
    _ ≤ 4 * (B*δ * (4*B)) := by gcongr; linarith [hc.norm]
    _ = (16 * B^2) * δ := by ring
    _ ≤ (B^3 / 2) * δ := by
      gcongr
      nlinarith [mul_nonneg (show 0 ≤ B^2 by positivity) (show 0 ≤ B-32 by linarith)]
    _ < _ := by linarith

omit [BottData 𝕜] [NormOneClass R₀] in
theorem Close.defect (𝕜 : Type) [RCLike 𝕜] [NormedAlgebra 𝕜 R₀] {q q' : Matrix ι ι (Ell1 G R₀)} (hc : Close B δ q q')
    (hB : 32 ≤ B) (hδ : 0 ≤ δ) (hsmall : B^3 * δ ≤ 1) : 4 * ‖q' - q' * q'‖ < 1 := by
  simpa only [RCLike.ofReal_one, one_smul, add_sub_cancel] using hc.segment (𝕜 := 𝕜) hB hδ hsmall zero_le_one le_rfl

omit [BottData 𝕜] [NormOneClass R₀] in
theorem Close.initial {q : Matrix ι ι (Ell1 G R₀)} {Λ : ℝ} (hΛ : 2 ≤ Λ)
    (hB : 32 * Λ ≤ B) (hδ : 8 * δ ≤ 1) (hn : ‖q‖ ≤ Λ) (hd : ‖q*q - q‖ ≤ δ) :
    Close B δ (idemFix q) q := by
  rw [norm_sub_rev] at hd
  have h0 : 0 ≤ δ := (norm_nonneg _).trans hd
  have h1 : 8 * ‖q - q*q‖ ≤ 1 := by linarith
  have h2 := norm_idemFix_sub_le' h1
  have h3 : ‖idemFix q - q‖ ≤ (2*Λ + 1) * (2 * δ) := h2.trans (by gcongr)
  refine ⟨idemFix_mul_self (by linarith [norm_nonneg (q - q*q)]), ?_, by linarith, ?_⟩
  · refine (norm_le_norm_sub_add (idemFix q) q).trans ?_
    nlinarith [mul_nonneg (show 0 ≤ 2*Λ+1 by linarith) (show 0 ≤ 1-2*δ by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ B - (2*Λ+1)*2 by linarith) h0]

end Bost.GradedLoc
