module

public import Bost.Loc.Slot

@[expose] public section

open scoped Matrix.Norms.Operator unitInterval
noncomputable section
namespace Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {ι : Type}
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {C B δ e : ℝ}
    {X : Type*} [TopologicalSpace X] [MulAction G X]
    {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]

variable {N K r : ℕ} (T : MatTrans 𝕜 G N K e)
    (b : Control 𝕜 m r C B ((T.Λ^K)⁻¹) e) (hB : 32*T.Λ ≤ B)

include b hB in
theorem close_lift (s : I) {p : Mat 𝕜 G ι} (hp : T.good p) :
    Close B ((T.Λ^K)⁻¹) (idemFix (T.lift s p)) (T.lift s p) :=
  Close.initial T.two_le hB b.eight (T.norm_le s hp) (T.almost_idem s hp)

include b in
theorem defect_lift (s : I) {p : Mat 𝕜 G ι} (hp : T.good p) :
    4 * ‖T.lift s p - T.lift s p * T.lift s p‖ < 1 := by
  rw [norm_sub_rev]
  linarith [T.almost_idem s hp, b.eight, b.nonneg]

structure Input (T : MatTrans 𝕜 G N K e) (c : Fam 𝕜 G X V ι) : Prop where
  goodp : ∀ z, T.good (c.p z)
  ctrlp : ∀ z s, Ctrl (fun i => c.lab i.2 z) (T.lift s (c.p z))
  goodq : ∀ z, T.good (c.q z)
  ctrlq : ∀ z s, Ctrl (fun i => c.lab i.2 z) (T.lift s (c.q z))

variable {T} {c : Fam 𝕜 G X V ι} (h : Input T c)

def deformation : Fam 𝕜 G X (V × I) (T.S × ι) :=
  Fam.ofAlmost (fun z => T.lift z.2 (c.p z.1)) (fun z => T.lift z.2 (c.q z.1))
    (fun i z => c.lab i.2 z.1)
    (T.continuous_lift continuous_snd (c.cont_p.comp continuous_fst) (fun z => h.goodp z.1))
    (T.continuous_lift continuous_snd (c.cont_q.comp continuous_fst) (fun z => h.goodq z.1))
    (fun i => (c.cont_lab i.2).comp continuous_fst)
    (fun z => defect_lift T b _ (h.goodp _)) (fun z => defect_lift T b _ (h.goodq _))
    (fun z => h.ctrlp _ _) (fun z => h.ctrlq _ _) (by
      obtain ⟨D,hD,ha⟩ := c.agree
      refine ⟨D ×ˢ Set.univ,hD.prod isCompact_univ, fun z hz => ?_⟩
      rw [ha z.1 (fun hh => hz ⟨hh,trivial⟩)])

theorem deformation_cls : ((deformation b h).at' 1).cls = c.cls := by
  rw [← Fam.cls_htpy]
  let a := restFam T.pt T.ref c
  have he : (c.add a).cls = ((deformation b h).at' 0).cls := by
    refine Fam.cls_congr (splitSlot T.pt) ?_ ?_ ?_
    · intro z i j
      change Matrix.fromBlocks (c.p z) 0 0 (restMat T.pt T.ref) i j =
        idemFix (T.lift 0 (c.p z)) _ _
      rw [T.start (h.goodp _), idemFix_of_idem (slot_idem _ _ _ (c.idem_p _))]
      exact slot_blocks _ _ _ _ _
    · intro z i j
      change Matrix.fromBlocks (c.q z) 0 0 (restMat T.pt T.ref) i j =
        idemFix (T.lift 0 (c.q z)) _ _
      rw [T.start (h.goodq _), idemFix_of_idem (slot_idem _ _ _ (c.idem_q _))]
      exact slot_blocks _ _ _ _ _
    · rintro z (i|j) <;> rfl
  rw [← he, Fam.cls_add, Fam.cls_degen (c := a) rfl, add_zero]

structure Labels (T : MatTrans 𝕜 G N K e) (c : Fam 𝕜 G X V ι) (m : ℕ) where
  l : V → T.S × ι → EFin G
  cl : ∀ i, Continuous fun z => l z i
  size : ∀ z i, (l z i).1.support.ncard ≤ m
  propp : ∀ z i j g, T.lift 1 (c.p z) i j g ≠ 0 → dist1 (l z i) (g • l z j) ≤ e
  propq : ∀ z i j g, T.lift 1 (c.q z) i j g ≠ 0 → dist1 (l z i) (g • l z j) ≤ e

def stdLabels (hm : N ≤ m) : Labels T c m where
  l _ i := T.z i.1
  cl _ := continuous_const
  size _ i := (T.card_supp i.1).trans hm
  propp z := T.prop (h.goodp z)
  propq z := T.prop (h.goodq z)

def initial (l : Labels T c m) : Stage 𝕜 G X V (T.S × ι) m 0 B ((T.Λ^K)⁻¹) e where
  c := (deformation b h).at' 1
  l := l.l
  cl := l.cl
  size := l.size
  t _ _ := 0
  ct _ := continuous_const
  p z := T.lift 1 (c.p z)
  cp := T.continuous_lift continuous_const c.cont_p h.goodp
  nearp z := close_lift T b hB _ (h.goodp z)
  suppp z i j g hg := ⟨l.propp z i j g hg, Or.inr fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  ctrlp z := h.ctrlp z 1
  q z := T.lift 1 (c.q z)
  cq := T.continuous_lift continuous_const c.cont_q h.goodq
  nearq z := close_lift T b hB _ (h.goodq z)
  suppq z i j g hg := ⟨l.propq z i j g hg, Or.inr fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  ctrlq z := h.ctrlq z 1
  agree := by
    obtain ⟨D,hD,ha⟩ := c.agree
    exact ⟨D,hD,fun z hz => congrArg (T.lift 1) (ha z hz)⟩

omit [BottData 𝕜] in
theorem pointInput (a : Fam 𝕜 G Pt V ι) (gp : ∀ z, T.good (a.p z)) (gq : ∀ z, T.good (a.q z)) :
    Input T a := ⟨gp,fun _ _ _ _ _ _ => Subsingleton.elim _ _,gq,fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩

end Bost.Loc
