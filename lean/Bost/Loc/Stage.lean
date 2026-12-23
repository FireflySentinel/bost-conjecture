module

public import Bost.Loc.Estimate
public import Bost.Loc.Limit

@[expose] public section

open scoped Matrix.Norms.Operator unitInterval
noncomputable section
namespace Bost.Loc

def shift (m : ℕ) := 32 / winW m
theorem shift_pos (m : ℕ) : 0 < shift m := div_pos (by norm_num) (winW_pos m)
theorem shift_mul (m : ℕ) : shift m * winW m = 32 := div_mul_cancel₀ _ (winW_pos m).ne'

structure Stage (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] (V : Type*) [TopologicalSpace V]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (m n : ℕ) (B δ e : ℝ) where
  c : Fam 𝕜 G X V ι
  l : V → ι → EFin G
  t : V → ℕ → ℝ
  cl : ∀ i, Continuous fun z => l z i
  ct : ∀ k, Continuous fun z => t z k
  size : ∀ z i, (l z i).1.support.ncard ≤ m
  p : V → Matrix ι ι (Ell1 G 𝕜)
  cp : Continuous p
  nearp : ∀ z, Close B δ (c.p z) (p z)
  suppp : ∀ z, Supp (rel m (shift m) (t z) n (l z) e) (p z)
  ctrlp : ∀ z, Ctrl (fun i => c.lab i z) (p z)
  q : V → Matrix ι ι (Ell1 G 𝕜)
  cq : Continuous q
  nearq : ∀ z, Close B δ (c.q z) (q z)
  suppq : ∀ z, Supp (rel m (shift m) (t z) n (l z) e) (q z)
  ctrlq : ∀ z, Ctrl (fun i => c.lab i z) (q z)
  agree : ∃ K : Set V, IsCompact K ∧ ∀ z, z ∉ K → p z = q z

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {C B δ e : ℝ}
    {X : Type*} [TopologicalSpace X] [MulAction G X]
    {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]

omit [TopologicalSpace X] in
theorem approxStep_ctrl (m n : ℕ) (L : ℝ) (l : ι → EFin G)
    (q : Matrix ι ι (Ell1 G 𝕜)) (r : BR 𝕜) {u : ι → X} (hq : Ctrl u q) :
    Ctrl (fun x => u x.1) (approxStep m n L l q r) := by
  have h := exactStep_ctrl m n L l q r hq
  have hd : Ctrl (fun x => u x.1) (refMat ι G 𝕜 (BottData.c 𝕜)) := (Ctrl.one u).skron _
  have hsub : Supp (fun i g j => u i.1 = g • u j.1)
      (exactStep m n L l q r - refMat ι G 𝕜 (BottData.c 𝕜)) := h.sub hd
  exact h.sub (hsub.dmul (fun x => outside m L (fun _ => r.2) n (l x.1)))

def extendTime (n : ℕ) (t : ℕ → ℝ) (r : ℝ) (k : ℕ) := if k = n then r else t k

omit [BottData 𝕜] [Fintype ι] [DecidableEq ι] in
theorem extend_supp {t : ℕ → ℝ} {l : ι → EFin G} {q : Matrix ι ι (Ell1 G 𝕜)}
    (h : Supp (rel m (shift m) t n l e) q) (r : ℝ) :
    Supp (rel m (shift m) (extendTime n t r) n l e) q := by
  intro i j g hg
  obtain ⟨hd,h'⟩ := h i j g hg
  exact ⟨hd, h'.imp_right fun ha k hk => by
    rw [extendTime, ite_eq_right hk.ne]; exact ha k hk⟩

namespace Stage
variable (d : Stage 𝕜 G X V ι m n B δ e)

def translated (f : W → V × BR 𝕜) (hf : IsProperMap f) (s : W → ℝ) (hs : Continuous s)
    (hs' : ∀ z, 0 ≤ s z ∧ s z ≤ shift m) : Fam 𝕜 G X W (ι × BI 𝕜) where
  lab i z := d.c.lab i.1 (f z).1
  cont_lab i := (d.c.cont_lab i.1).comp hf.continuous.fst
  p z := exactStep m n (s z) (d.l (f z).1) (d.c.p (f z).1) (f z).2
  cont_p := continuous_exactStep _ _ hs
    (fun i => (d.cl i).comp hf.continuous.fst) (d.c.cont_p.comp hf.continuous.fst) hf.continuous.snd
  idem_p _ := exactStep_idem _ _ _ _ _ _
  ctrl_p _ := exactStep_ctrl _ _ _ _ _ _ (d.c.ctrl_p _)
  q z := exactStep m n (s z) (d.l (f z).1) (d.c.q (f z).1) (f z).2
  cont_q := continuous_exactStep _ _ hs
    (fun i => (d.cl i).comp hf.continuous.fst) (d.c.cont_q.comp hf.continuous.fst) hf.continuous.snd
  idem_q _ := exactStep_idem _ _ _ _ _ _
  ctrl_q _ := exactStep_ctrl _ _ _ _ _ _ (d.c.ctrl_q _)
  agree := by
    obtain ⟨K,hK,he⟩ := d.c.agree
    refine ⟨f ⁻¹' (K ×ˢ Metric.closedBall 0 34), hf.isCompact_preimage
      (hK.prod (isCompact_closedBall _ _)), fun z hz => ?_⟩
    by_cases h : (f z).1 ∈ K
    · have hr : 2 + s z * winW m ≤ ‖(f z).2‖ := by
        have hb : ¬ (f z).2 ∈ Metric.closedBall 0 34 := fun h' => hz ⟨h,h'⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hb
        linarith [mul_le_mul_of_nonneg_right (hs' z).2 (winW_pos m).le, shift_mul m]
      rw [exactStep_large _ _ _ _ _ _ (hs' _).1 (d.c.idem_p _) hr,
        exactStep_large _ _ _ _ _ _ (hs' _).1 (d.c.idem_q _) hr]
    · rw [he _ h]

def step (f : W ≃ₜ V × BR 𝕜)
    (hC : Uniform 𝕜 C) (hB : 32 ≤ B) (hCB : C ≤ B)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (he : 0 ≤ e) (hs : shift m * (9*e) ≤ 1/2) :
    Stage 𝕜 G X W (ι × BI 𝕜) m (n+1) (B^30) δ (9*e) where
  c := d.translated f f.isProperMap (fun _ => shift m) continuous_const
    (fun _ => ⟨(shift_pos m).le, le_rfl⟩)
  l z i := d.l (f z).1 i.1
  t z := extendTime n (d.t (f z).1) (f z).2.2
  cl i := (d.cl i.1).comp f.continuous.fst
  ct k := by
    by_cases hk : k = n
    · simp only [extendTime, hk, ite_true]; exact f.continuous.snd.snd
    · simp only [extendTime, ite_eq_right hk]; exact (d.ct k).comp f.continuous.fst
  size z i := d.size _ _
  p z := approxStep m n (shift m) (d.l (f z).1) (d.p (f z).1) (f z).2
  cp := continuous_approxStep _ _ continuous_const (fun i => (d.cl i).comp f.continuous.fst)
    (d.cp.comp f.continuous.fst) f.continuous.snd
  nearp z := (d.nearp _).step hC hB hCB hδ hδ' (shift_pos _).le he hs
    (extend_supp (d.suppp _) (f z).2.2) _ (by simp [extendTime])
  suppp z := by
    have h := localized_supp he (extend_supp (d.suppp (f z).1) (f z).2.2)
      (BottData.Y (𝕜 := 𝕜) (f z).2.1 - 1) (BottData.Y' (f z).2.1 - 1)
    unfold localized χ outside at h
    simp only [show extendTime n (d.t (f z).1) (f z).2.2 n = (f z).2.2 by simp [extendTime]] at h
    exact h
  ctrlp z := approxStep_ctrl _ _ _ _ _ _ (d.ctrlp _)
  q z := approxStep m n (shift m) (d.l (f z).1) (d.q (f z).1) (f z).2
  cq := continuous_approxStep _ _ continuous_const (fun i => (d.cl i).comp f.continuous.fst)
    (d.cq.comp f.continuous.fst) f.continuous.snd
  nearq z := (d.nearq _).step hC hB hCB hδ hδ' (shift_pos _).le he hs
    (extend_supp (d.suppq _) (f z).2.2) _ (by simp [extendTime])
  suppq z := by
    have h := localized_supp he (extend_supp (d.suppq (f z).1) (f z).2.2)
      (BottData.Y (𝕜 := 𝕜) (f z).2.1 - 1) (BottData.Y' (f z).2.1 - 1)
    unfold localized χ outside at h
    simp only [show extendTime n (d.t (f z).1) (f z).2.2 n = (f z).2.2 by simp [extendTime]] at h
    exact h
  ctrlq z := approxStep_ctrl _ _ _ _ _ _ (d.ctrlq _)
  agree := by
    obtain ⟨K,hK,ha⟩ := d.agree
    refine ⟨f ⁻¹' (K ×ˢ Metric.closedBall 0 34), f.isProperMap.isCompact_preimage
      (hK.prod (isCompact_closedBall _ _)), fun z hz => ?_⟩
    by_cases h : (f z).1 ∈ K
    · have hr : 2 + shift m * winW m ≤ ‖(f z).2‖ := by
        have hb : ¬ (f z).2 ∈ Metric.closedBall 0 34 := fun h' => hz ⟨h,h'⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hb
        linarith [shift_mul m]
      rw [approxStep_large _ _ _ _ _ _ (shift_pos _).le hr,
        approxStep_large _ _ _ _ _ _ (shift_pos _).le hr]
    · rw [ha _ h]

theorem cls_step (f : W ≃ₜ V × BR 𝕜)
    (hC : Uniform 𝕜 C) (hB : 32 ≤ B) (hCB : C ≤ B)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (he : 0 ≤ e) (hs : shift m * (9*e) ≤ 1/2) :
    (d.step f hC hB hCB hδ hδ' he hs).c.cls =
      KC.comap f f.isProperMap (KC.bott d.c.cls) := by
  let H := d.translated (f ∘ Prod.fst : W × I → _) (f.isProperMap.comp isProperMap_fst_of_compactSpace)
    (fun z => (z.2 : ℝ) * shift m) ((continuous_subtype_val.comp continuous_snd).mul continuous_const)
    (fun z => ⟨mul_nonneg z.2.2.1 (shift_pos m).le,
      mul_le_of_le_one_left (shift_pos m).le z.2.2.2⟩)
  rw [← Fam.cls_bott, ← Fam.cls_comap]
  symm
  refine Fam.cls_eq_of_htpy H (Fam.ext ?_ ?_ rfl) (Fam.ext ?_ ?_ rfl)
  · funext w
    change exactStep m n (0 * shift m) (d.l (f w).1) (d.c.p (f w).1) (f w).2 = _
    rw [zero_mul, exactStep_zero _ _ _ _ _ (d.c.idem_p _)]
    rfl
  · funext w
    change exactStep m n (0 * shift m) (d.l (f w).1) (d.c.q (f w).1) (f w).2 = _
    rw [zero_mul, exactStep_zero _ _ _ _ _ (d.c.idem_q _)]
    rfl
  · funext w
    change exactStep m n (1 * shift m) (d.l (f w).1) (d.c.p (f w).1) (f w).2 = _
    rw [one_mul]
    rfl
  · funext w
    change exactStep m n (1 * shift m) (d.l (f w).1) (d.c.q (f w).1) (f w).2 = _
    rw [one_mul]
    rfl

end Stage
end Bost.Loc
