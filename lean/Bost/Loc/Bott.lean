import Bost.Loc.Smooth
import Bost.KRadial

/-! # Continuous Bott steps for pairs of idempotents and their approximants -/

open scoped Matrix.Norms.Operator
noncomputable section
namespace Bost.Loc
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Type*} [TopologicalSpace Z]

omit [BottData 𝕜] [Fintype ι] [DecidableEq ι] in
theorem continuous_dmul {w : Z → ι → ℝ} {p : Z → Matrix ι ι (Ell1 G 𝕜)}
    (hw : ∀ i, Continuous fun z => w z i) (hp : Continuous p) :
    Continuous fun z => dmul (w z) (p z) :=
  continuous_matrix fun i j => by
    have hc : Continuous fun z => (w z i : 𝕜) := RCLike.continuous_ofReal.comp (hw i)
    exact hc.smul (hp.matrix_elem i j)

omit [BottData 𝕜] in
theorem continuous_clB {p : Z → Matrix ι ι (Ell1 G 𝕜)} {c : ℕ}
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

def exactStep (m n : ℕ) (L : ℝ) (l : ι → EFin G) (q : Matrix ι ι (Ell1 G 𝕜)) (r : BR 𝕜) :=
  clB (dmul (fun i => ramp (L * gap m n (l i) - r.2)) q)
    (BottData.Y r.1 - 1) (BottData.Y' r.1 - 1)

def approxStep (m n : ℕ) (L : ℝ) (l : ι → EFin G) (q : Matrix ι ι (Ell1 G 𝕜)) (r : BR 𝕜) :=
  localized m L (fun _ => r.2) n l q (BottData.Y r.1 - 1) (BottData.Y' r.1 - 1)

theorem continuous_exactStep (m n : ℕ) {L : Z → ℝ} {l : Z → ι → EFin G}
    {q : Z → Matrix ι ι (Ell1 G 𝕜)} {r : Z → BR 𝕜}
    (hL : Continuous L) (hl : ∀ i, Continuous fun z => l z i)
    (hq : Continuous q) (hr : Continuous r) :
    Continuous fun z => exactStep m n (L z) (l z) (q z) (r z) :=
  continuous_clB (continuous_dmul (fun i =>
    continuous_ramp.comp ((hL.mul (continuous_gap (hl i) m n)).sub hr.snd)) hq)
    ((BottData.cont_Y.comp hr.fst).sub continuous_const)
    ((BottData.cont_Y'.comp hr.fst).sub continuous_const)

theorem continuous_approxStep (m n : ℕ) {L : Z → ℝ} {l : Z → ι → EFin G}
    {q : Z → Matrix ι ι (Ell1 G 𝕜)} {r : Z → BR 𝕜}
    (hL : Continuous L) (hl : ∀ i, Continuous fun z => l z i)
    (hq : Continuous q) (hr : Continuous r) :
    Continuous fun z => approxStep m n (L z) (l z) (q z) (r z) := by
  have he := continuous_exactStep m n hL hl hq hr
  exact he.sub (continuous_dmul (fun x => continuous_ramp.comp
    (((hL.mul (continuous_gap (hl x.1) m n)).sub hr.snd).abs.sub continuous_const))
    (he.sub continuous_const))

variable (m n : ℕ) (L : ℝ) (l : ι → EFin G) (q : Matrix ι ι (Ell1 G 𝕜)) (r : BR 𝕜)

theorem exactStep_idem : exactStep m n L l q r * exactStep m n L l q r =
    exactStep m n L l q r := clB_idem _ _ _

theorem exactStep_zero (hq : q * q = q) :
    exactStep m n 0 l q r = Cyc.bottMat q r := by
  simp only [exactStep, zero_mul, zero_sub, dmul_const]
  exact clB_smul hq _ _ _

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
    (hs.dmul (fun i => ramp (L * gap m n (l i) - r.2)))
    (clList (BottData.Y r.1 - 1) (BottData.Y' r.1 - 1)) h

theorem exactStep_large (hL : 0 ≤ L) (hq : q * q = q)
    (h : 2 + L * winW m ≤ ‖r‖) :
    exactStep m n L l q r = refMat ι G 𝕜 (BottData.c 𝕜) := by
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

theorem approxStep_large (hL : 0 ≤ L) (h : 2 + L * winW m ≤ ‖r‖) :
    approxStep m n L l q r = refMat ι G 𝕜 (BottData.c 𝕜) := by
  have h0 := mul_nonneg hL (winW_pos m).le
  rw [Prod.norm_def, le_max_iff] at h
  unfold approxStep localized
  dsimp only
  rcases h with h | h
  · rw [BottData.one_of_large _ (by linarith), BottData.one_of_large' _ (by linarith),
      sub_self, clB_zero]
    unfold refMat
    rw [sub_self, show ∀ f : ι × BI 𝕜 → ℝ,
      dmul f (0 : Matrix (ι × BI 𝕜) (ι × BI 𝕜) (Ell1 G 𝕜)) = 0 from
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

end Bost.Loc
