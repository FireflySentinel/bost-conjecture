module

public import Bost.Loc.Bridge

@[expose] public section

open scoped Matrix.Norms.Operator unitInterval
noncomputable section
namespace Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {ι κ ρ : Type} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {C B δ e : ℝ}
    {X : Type*} [TopologicalSpace X] [MulAction G X]
    {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

variable {N K R : ℕ} {T : MatTrans 𝕜 G N K e}
    {a : Fam 𝕜 G (EFin G) V ι} {b : Fam 𝕜 G Pt V κ}
    {H : Fam 𝕜 G Pt (V × I) (ι ⊕ κ)}

def moving (T : MatTrans 𝕜 G N K e) (a : Fam 𝕜 G (EFin G) V ι)
    (z : V × I) (i : T.S × (ι ⊕ κ)) : EFin G :=
  Sum.elim (fun j => EFin.mix z.2 (a.lab j z.1) (T.z i.1)) (fun _ => T.z i.1) i.2

omit [BottData 𝕜] in
theorem move_prop {p : Mat 𝕜 G ι} {q : Mat 𝕜 G κ} (hp : T.good p) (hq : T.good q)
    {w : Mat 𝕜 G (ι ⊕ κ)} (hw : T.good w) (he : w = Matrix.fromBlocks p 0 0 q)
    (z : V × I) (hc : Ctrl (fun i => a.lab i z.1) p) :
    ∀ i j g, T.lift 1 w i j g ≠ 0 →
      dist1 (moving T a z i) (g • moving T a z j) ≤ e := by
  rintro ⟨i,u⟩ ⟨j,v⟩ g hg
  have hh := T.prop hw _ _ _ hg
  rw [he,T.blocks 1 hp hq] at hg
  rcases u with x | x <;> rcases v with y | y
  · have hxy := T.ctrl 1 hp hc (i,x) (j,y) g hg
    change a.lab x z.1 = g • a.lab y z.1 at hxy
    change dist1 (EFin.mix _ _ _) (g • EFin.mix _ _ _) ≤ _
    rw [EFin.smul_mix,hxy]
    refine (dist1_mix_le _ _ _ _ _).trans ?_
    rw [dist1_self,mul_zero,zero_add]
    exact (mul_le_of_le_one_left (dist1_nonneg _ _) z.2.2.2).trans hh
  · exact (hg rfl).elim
  · exact (hg rfl).elim
  · exact hh

structure Join (T : MatTrans 𝕜 G N K e) (a : Fam 𝕜 G (EFin G) V ι)
    (b : Fam 𝕜 G Pt V κ) (H : Fam 𝕜 G Pt (V × I) (ι ⊕ κ)) (R : ℕ) : Prop where
  pos : 0 ≤ e
  size : ∀ z i, (a.lab i z).1.support.ncard ≤ R
  ga : Input T a
  gb : Input T b
  gH : Input T H
  deg : b.p = b.q
  last : ∀ z, H.p (z,1) = H.q (z,1)
  p : ∀ z, H.p (z,0) = Matrix.fromBlocks (a.p z) 0 0 (b.p z)
  q : ∀ z, H.q (z,0) = Matrix.fromBlocks (a.q z) 0 0 (b.q z)

namespace Join
variable (h : Join T a b H R)

def left : Labels T a (R+N) where
  l z i := a.lab i.2 z
  cl i := a.cont_lab i.2
  size z i := (h.size z i.2).trans (Nat.le_add_right _ _)
  propp z i j g hg := by
    have he : a.lab i.2 z = g • a.lab j.2 z := h.ga.ctrlp z 1 i j g hg
    rw [he,dist1_self]
    exact h.pos
  propq z i j g hg := by
    have he : a.lab i.2 z = g • a.lab j.2 z := h.ga.ctrlq z 1 i j g hg
    rw [he,dist1_self]
    exact h.pos

def frozen (H : Fam 𝕜 G Pt (V × I) (ι ⊕ κ)) :=
  H.pull (fun z : V × I => (z.1,0)) (continuous_fst.prodMk continuous_const) (by
    obtain ⟨D,hD,ha⟩ := H.agree
    exact ⟨(Prod.fst '' D) ×ˢ Set.univ,(hD.image continuous_fst).prod isCompact_univ,
      fun z hz => ha _ fun hh => hz ⟨⟨_,hh,rfl⟩,trivial⟩⟩)

include h in
omit [BottData 𝕜] in
theorem frozenInput : Input T (frozen H) :=
  pointInput _ (fun z => h.gH.goodp (z.1,0)) (fun z => h.gH.goodq (z.1,0))

def slide : Labels T (frozen H) (R+N) where
  l := moving T a
  cl := by
    rintro ⟨s,i|i⟩
    · exact EFin.continuous_mix continuous_snd ((a.cont_lab i).comp continuous_fst) continuous_const
    · exact continuous_const
  size := by
    rintro z ⟨s,i|i⟩
    · exact (EFin.ncard_mix_le _ _ _).trans (Nat.add_le_add (h.size z.1 i) (T.card_supp s))
    · exact (T.card_supp s).trans (Nat.le_add_left _ _)
  propp z := move_prop (h.ga.goodp z.1) (h.gb.goodp z.1) (h.gH.goodp _)
    (h.p z.1) z (a.ctrl_p _)
  propq z := move_prop (h.ga.goodq z.1) (h.gb.goodq z.1) (h.gH.goodq _)
    (h.q z.1) z (a.ctrl_q _)

omit [BottData 𝕜] in
theorem start_blocks {p : Mat 𝕜 G ι} {q : Mat 𝕜 G κ} {w : Mat 𝕜 G (ι ⊕ κ)}
    (hp : T.good p) (hq : T.good q) (hw : w = Matrix.fromBlocks p 0 0 q) :
    Blocks (Equiv.prodSumDistrib T.S ι κ).symm (T.lift 1 p) (T.lift 1 q) (T.lift 1 w) := by
  rw [Blocks,hw,T.blocks 1 hp hq]
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]

theorem kill {j : ℕ}
    {a : Fam 𝕜 G (EFin G) (V × (Fin j → BR 𝕜)) ι} {b : Fam 𝕜 G Pt (V × (Fin j → BR 𝕜)) κ}
    {H : Fam 𝕜 G Pt ((V × (Fin j → BR 𝕜)) × I) (ι ⊕ κ)}
    (hh : Join T a b H R) (u : Control 𝕜 (R+N) (R+N+1) C B ((T.Λ^K)⁻¹) e)
    (hB : 32*T.Λ ≤ B) :
    ∃ k hjk, bottTrans 𝕜 G (EFin G) V j k hjk a.cls = 0 := by
  let A := initial u hB hh.ga hh.left
  let D := initial u hB hh.gb (stdLabels hh.gb (Nat.le_add_left N R))
  let F := initial u hB hh.frozenInput hh.slide
  let M := initial u hB hh.gH (stdLabels hh.gH (Nat.le_add_left N R))
  have hb : Bridge (Equiv.prodSumDistrib T.S ι κ).symm A D F M := by
    constructor
    · intro; rfl
    · intro; rfl
    · rintro z ⟨s,i⟩; exact EFin.mix_zero _ _
    · intro z i; rfl
    · exact fun z => start_blocks (hh.ga.goodp _) (hh.gb.goodp _) (hh.p z)
    · exact fun z => start_blocks (hh.ga.goodq _) (hh.gb.goodq _) (hh.q z)
    · intro; rfl
    · intro z; funext i
      rcases i with ⟨s,i|i⟩
      · exact EFin.mix_one _ _
      · rfl
    · intro; rfl
    · intro; rfl
    · exact fun z => congrArg (T.lift 1) (congrFun hh.deg z)
    · exact fun z => congrArg (T.lift 1) (hh.last z)
  refine hb.kill u (by simp) _ le_rfl ?_
  rw [bottTrans_self, AddMonoidHom.id_apply]
  exact deformation_cls u hh.ga

end Join
end Bost.Loc
