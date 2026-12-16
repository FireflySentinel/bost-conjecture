import Bost.Loc.Activity

open scoped Matrix.Norms.Operator
noncomputable section

namespace Bost.Loc
variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [Group G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℕ}
    {m n : ℕ} {L : ℝ} {t : ℕ → ℝ}

def refMat (ι G 𝕜 : Type*) [Group G] [RCLike 𝕜] [DecidableEq ι] (c : ℕ) :
    Matrix (ι × Fin 2 × Fin c) (ι × Fin 2 × Fin c) (Ell1 G 𝕜) :=
  skron 1 (cp (𝕜 := 𝕜) (c := c) !![1, 0; 0, 0])

def outside (m : ℕ) (L : ℝ) (t : ℕ → ℝ) (n : ℕ) (x : EFin G) : ℝ :=
  ramp (|L * gap m n x - t n| - 3/2)

/-- Cut the rows of the clutching idempotent off continuously, retaining the reference
idempotent outside the strip. -/
def localized (m : ℕ) (L : ℝ) (t : ℕ → ℝ) (n : ℕ) (l : ι → EFin G)
    (q : Matrix ι ι (Ell1 G 𝕜)) (y y' : Matrix (Fin c) (Fin c) 𝕜) :=
  let A := clB (dmul (fun i => χ m L t n (l i)) q) y y'
  A - dmul (fun x => outside m L t n (l x.1)) (A - refMat ι G 𝕜 c)

theorem localized_supp {l : ι → EFin G} {e : ℝ} (he : 0 ≤ e)
    {q : Matrix ι ι (Ell1 G 𝕜)} (hs : Supp (rel m L t n l e) q)
    (y y' : Matrix (Fin c) (Fin c) 𝕜) :
    Supp (rel m L t (n+1) (fun x => l x.1) (9*e)) (localized m L t n l q y y') := by
  intro x z g h
  let A := clB (dmul (fun i => χ m L t n (l i)) q) y y'
  let D := refMat ι G 𝕜 c
  have hd : D x z g ≠ 0 → rel m L t (n+1) l (9*e) x.1 g z.1 := by
    intro hg
    obtain ⟨h1,rfl⟩ := one_path (skron_path (A := (1 : Matrix ι ι (Ell1 G 𝕜)))
      (e := cp (𝕜 := 𝕜) (c := c) !![1,0;0,0]) hg)
    exact h1 ▸ (rel_family m L t (n+1) l).refl _ _ (by positivity)
  by_cases hD : D x z g = 0
  · have hA : A x z g ≠ 0 := by
      intro ha
      apply h
      change (A - dmul _ (A - D)) x z g = 0
      rw [Matrix.sub_apply, Ell1.sub_apply, dmul, Ell1.smul_apply, Matrix.sub_apply, Ell1.sub_apply,
        ha, hD, sub_zero, smul_zero, sub_zero]
    have hr := prodF_path (rel_family m L t n l) he (hs.dmul (fun i => χ m L t n (l i))) (clList y y') hA
    rw [length_clList] at hr
    change rel m L t n l (9*e) x.1 g z.1 at hr
    refine ⟨hr.1, hr.2.imp_right fun ha k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
    · exact ha k hk
    · by_contra! hb
      have ho : outside m L t k (l x.1) = 1 := ramp_of_ge (by linarith)
      apply h
      change (A - dmul (fun u => outside m L t k (l u.1)) (A - D)) x z g = 0
      rw [Matrix.sub_apply, dmul, ho, RCLike.ofReal_one, one_smul, Matrix.sub_apply, sub_sub_cancel, hD]
  · exact hd hD

theorem localized_near {l : ι → EFin G} {e δ C Λ : ℝ}
    (hL : 0 ≤ L) (hsmall : L * (9 * e) ≤ 1/2)
    (he : 0 ≤ e) (hC : 1 ≤ C) (hΛ : 1 ≤ Λ)
    {q q' : Matrix ι ι (Ell1 G 𝕜)} (hq : q * q = q) (hqΛ : ‖q‖ ≤ Λ) (hqΛ' : ‖q'‖ ≤ Λ)
    (hqq : ‖q - q'‖ ≤ δ) (hs : Supp (rel m L t n l e) q') {y y' : Matrix (Fin c) (Fin c) 𝕜}
    (hy1 : (1 + y) * (1 + y') = 1) (hy2 : (1 + y') * (1 + y) = 1)
    (hl : ∀ s ∈ clList y y', ‖s.1‖ ≤ C ∧ ‖s.2‖ ≤ C) :
    ‖clB (dmul (fun i => χ m L t n (l i)) q) y y' - localized m L t n l q' y y'‖ ≤
      18 * (2 * C * Λ) ^ 9 * δ := by
  let w := fun i => χ m L t n (l i)
  let u := fun x : ι × Fin 2 × Fin c => outside m L t n (l x.1)
  have h0 : ∀ i, 0 ≤ w i := fun _ => ramp_nonneg _
  have h1 : ∀ i, w i ≤ 1 := fun _ => ramp_le_one _
  have hR := rel_family m L t n l
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hqq
  have hlip : ∀ B B' : Matrix ι ι (Ell1 G 𝕜), ‖B‖ ≤ Λ → ‖B'‖ ≤ Λ → ‖B - B'‖ ≤ δ →
      ‖clB B y y' - clB B' y y'‖ ≤ 9 * (2 * C * Λ) ^ 9 * δ := by
    intro B B' hB hB' hBB
    have := norm_prodF_sub_le hC hΛ hB hB' (clList y y') hl
    rw [length_clList] at this
    refine this.trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left hBB (by positivity)
  have hA := hlip (dmul w q) (dmul w q') ((norm_dmul_le h0 h1 q).trans hqΛ)
    ((norm_dmul_le h0 h1 q').trans hqΛ') (by rw [dmul_sub]; exact (norm_dmul_le h0 h1 _).trans hqq)
  let A := clB (dmul w q') y y'
  have htail : ‖dmul u (A - refMat ι G 𝕜 c)‖ ≤ 9 * (2 * C * Λ)^9 * δ := by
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
      have h5 : clB (dmul w q') y y' x = clB ((w x.1 : 𝕜) • q') y y' x := by
        have := prodF_row_congr hR he hs (χ := w) (c := w x.1) x (clList y y') 0 le_rfl 1
          (fun y g hg => by
            obtain ⟨rfl, rfl⟩ := one_path hg
            exact hR.refl _ _ le_rfl)
          (fun g j hg => h4 g j (by rw [length_clList] at hg; push_cast at hg; rwa [zero_add] at hg))
        rwa [one_mul, one_mul] at this
      have hn : ∀ B : Matrix ι ι (Ell1 G 𝕜), ‖(w x.1 : 𝕜) • B‖ ≤ ‖B‖ := fun B => by
        rw [← dmul_const]; exact norm_dmul_le (fun _ => h0 _) (fun _ => h1 _) B
      have hB := hlip ((w x.1 : 𝕜) • q') ((w x.1 : 𝕜) • q) ((hn _).trans hqΛ') ((hn _).trans hqΛ)
        (by rw [← smul_sub]; exact (hn _).trans (by rw [norm_sub_rev]; exact hqq))
      apply le_trans _ ((Ell1.matrix_row_sum_le _ x).trans hB)
      refine Finset.sum_le_sum fun z _ => ?_
      rw [dmul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (show 0 ≤ u x from ramp_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (show u x ≤ 1 from ramp_le_one _)).trans ?_
      rw [clB_const hq h3 hy1 hy2, Matrix.sub_apply, Matrix.sub_apply]
      unfold A refMat
      rw [h5]
  change ‖clB (dmul w q) y y' - (A - dmul u (A - refMat ι G 𝕜 c))‖ ≤ _
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  unfold A at *
  linarith

end Bost.Loc
