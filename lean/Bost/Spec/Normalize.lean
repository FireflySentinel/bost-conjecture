module

public import Bost.Spec.Shear

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix

omit [TopologicalSpace X] [Fintype ι] [DecidableEq ι] in
theorem ctrl_blocks {l : ι → X} {a b c d : Mat 𝕜 G ι} (ha : Ctrl l a) (hb : Ctrl l b)
    (hc : Ctrl l c) (hd : Ctrl l d) : Ctrl (Sum.elim l l) (fromBlocks a b c d) := by
  rintro (i|i) (j|j) g h
  · exact ha i j g h
  · exact hb i j g h
  · exact hc i j g h
  · exact hd i j g h

omit [TopologicalSpace X] in
theorem ctrl_turn {l : ι → X} {x : Mat 𝕜 G ι} (h : Ctrl l x) :
    Ctrl (Sum.elim l l) (turn x) := by
  have hu := ctrl_blocks (Ctrl.one l) h.neg (Ctrl.zero l) (Ctrl.one l)
  have hl := ctrl_blocks (Ctrl.one l) (Ctrl.zero l) h (Ctrl.one l)
  exact (hu.mul hl).mul hu

omit [TopologicalSpace X] in
theorem ctrl_conjugate {l : ι → X} {p q : Mat 𝕜 G ι} (hp : Ctrl l p) (hq : Ctrl l q) (s : ℝ) :
    Ctrl (Sum.elim l l) (conjugate s p q) := by
  have h := (Ctrl.one l).sub hq
  exact ((ctrl_turn (h.smul s)).mul (hp.fromBlocks h)).mul (ctrl_turn (h.smul s).neg)

section
variable {Z : Type*} [TopologicalSpace Z]
theorem cont_turn {x : Z → Mat 𝕜 G ι} (h : Continuous x) :
    Continuous fun z => turn (x z) := by
  have hu : Continuous fun z => upper (-(x z)) :=
    continuous_const.matrix_fromBlocks h.neg continuous_const continuous_const
  have hl : Continuous fun z => lower (x z) :=
    continuous_const.matrix_fromBlocks continuous_const h continuous_const
  exact (hu.mul hl).mul hu

theorem cont_conjugate {p q : Z → Mat 𝕜 G ι} {s : Z → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hs : Continuous s) :
    Continuous fun z => conjugate (s z) (p z) (q z) := by
  have hn : Continuous fun z => 1 - q z := continuous_const.sub hq
  exact ((cont_turn (hs.smul hn)).mul
    (hp.matrix_fromBlocks continuous_const continuous_const hn)).mul (cont_turn (hs.smul hn).neg)

end

def slide (c : Fam 𝕜 G X V ι) : Fam 𝕜 G X (V × I) (ι ⊕ ι) where
  p z := conjugate z.2 (c.p z.1) (c.q z.1)
  q z := conjugate z.2 (c.q z.1) (c.q z.1)
  lab i z := Sum.elim c.lab c.lab i z.1
  cont_p := cont_conjugate (c.cont_p.comp continuous_fst) (c.cont_q.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)
  cont_q := cont_conjugate (c.cont_q.comp continuous_fst) (c.cont_q.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)
  cont_lab := by rintro (i|i) <;> exact (c.cont_lab i).comp continuous_fst
  idem_p z := conjugate_idem (c.idem_p _) (c.idem_q _) _
  idem_q z := conjugate_idem (c.idem_q _) (c.idem_q _) _
  ctrl_p z := by
    rw [show (fun i => Sum.elim c.lab c.lab i z.1) =
      Sum.elim (fun i => c.lab i z.1) (fun i => c.lab i z.1) by funext i; cases i <;> rfl]
    exact ctrl_conjugate (c.ctrl_p _) (c.ctrl_q _) _
  ctrl_q z := by
    rw [show (fun i => Sum.elim c.lab c.lab i z.1) =
      Sum.elim (fun i => c.lab i z.1) (fun i => c.lab i z.1) by funext i; cases i <;> rfl]
    exact ctrl_conjugate (c.ctrl_q _) (c.ctrl_q _) _
  agree := by
    obtain ⟨K,hK,h⟩ := c.agree
    exact ⟨K ×ˢ Set.univ,hK.prod isCompact_univ,fun z hz => by rw [h z.1 (fun h => hz ⟨h,trivial⟩)]⟩

def complement (c : Fam 𝕜 G X V ι) : Fam 𝕜 G X V ι where
  p z := 1 - c.q z
  q z := 1 - c.q z
  lab := c.lab
  cont_p := continuous_const.sub c.cont_q
  cont_q := continuous_const.sub c.cont_q
  cont_lab := c.cont_lab
  idem_p _z := comp_idem (c.idem_q _)
  idem_q _z := comp_idem (c.idem_q _)
  ctrl_p _z := (Ctrl.one _).sub (c.ctrl_q _)
  ctrl_q _z := (Ctrl.one _).sub (c.ctrl_q _)
  agree := ⟨∅,isCompact_empty,fun _ _ => rfl⟩

def normPair (c : Fam 𝕜 G X V ι) := (slide c).at' 1

theorem normPair_q (c : Fam 𝕜 G X V ι) (z : V) :
    (normPair c).q z = base ι (Ell1 G 𝕜) := conjugate_self (c.idem_q z)

theorem normPair_cls [BottData 𝕜] (c : Fam 𝕜 G X V ι) :
    (normPair c).cls = c.cls := by
  have he : (slide c).at' 0 = c.add (complement c) := by
    refine Fam.ext ?_ ?_ rfl
    · exact funext fun z => conjugate_zero (c.p z) (c.q z)
    · exact funext fun z => conjugate_zero (c.q z) (c.q z)
  rw [normPair,← Fam.cls_htpy (slide c),he,Fam.cls_add,Fam.cls_degen (c := complement c) rfl,add_zero]

end Bost.Spec
