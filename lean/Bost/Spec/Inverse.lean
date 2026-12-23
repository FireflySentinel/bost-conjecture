module

public import Bost.Spec.Std

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix

theorem normalized_congr {c : Fam 𝕜 G X V ι} {d : Fam 𝕜 G X V κ} (e : ι ≃ κ)
    (hp : ∀ z i j, c.p z i j = d.p z (e i) (e j))
    (hq : ∀ z i j, c.q z i j = d.q z (e i) (e j))
    (hl : ∀ z i, c.lab i z = d.lab (e i) z) : (normalize c).cls = (normalize d).cls := by
  apply Std.cls_iso
  refine ⟨Equiv.sumCongr e e,?_,?_,?_⟩
  · intro z i j
    change (normPair c).p z i j = (normPair d).p z _ _
    rw [normPair_p,normPair_p,show c.p z = (d.p z).submatrix e e from Matrix.ext (hp z),
      show c.q z = (d.q z).submatrix e e from Matrix.ext (hq z),double_reindex]
    rfl
  · intro z i j
    change (normPair c).q z i j = (normPair d).q z _ _
    rw [normPair_q,normPair_q]
    rcases i with i|i <;> rcases j with j|j
    · exact congrFun (congrFun (submatrix_one_equiv (α := Ell1 G 𝕜) e).symm i) j
    all_goals rfl
  · intro z i
    rcases i with i|i <;> exact hl z i

theorem normalized_add (c : Fam 𝕜 G X V ι) (d : Fam 𝕜 G X V κ) :
    (normalize (c.add d)).cls = (normalize c).cls + (normalize d).cls := by
  rw [← Std.cls_block]
  apply Std.cls_iso
  refine ⟨Equiv.refl _,?_,?_,?_⟩
  · intro z i j
    change (normPair (c.add d)).p z i j =
      fromBlocks ((normPair c).p z) 0 0 ((normPair d).p z)
        ((Equiv.sumSumSumComm ι κ ι κ) i) ((Equiv.sumSumSumComm ι κ ι κ) j)
    rw [normPair_p,normPair_p,normPair_p]
    exact congrFun (congrFun (double_blocks (c.p z) (c.q z) (d.p z) (d.q z)) i) j
  · intro z i j
    rw [Std.fixed,Std.fixed]
    rfl
  · rintro z ((i|i)|(i|i)) <;> rfl

theorem normalized_degen {c : Fam 𝕜 G X V ι} (h : c.p = c.q) : (normalize c).cls = 0 := by
  apply Std.cls_degen
  funext z
  change conjugate (𝕜 := 𝕜) 1 (c.p z) (c.q z) = conjugate 1 (c.q z) (c.q z)
  rw [h]

variable [BottData 𝕜]

omit [BottData 𝕜] in
theorem norm_at (H : Fam 𝕜 G X (V × I) ι) (s : I) :
    (normalize (H.at' s)).cls = ((normalize H).at' s).cls := by
  apply Std.cls_iso
  refine ⟨Equiv.refl _,fun _ _ _ => rfl,fun _ _ _ => rfl,?_⟩
  rintro z (i|i) <;> rfl

def inverse : KC 𝕜 G X V →+ Std.K 𝕜 G X V :=
  KC.lift (fun c => (normalize c.fam).cls) (KC.lift_rel _ (by
    intro c d
    exact (normalized_congr (c := (c.add d).fam) (d := c.fam.add d.fam)
      finSumFinEquiv.symm (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by
        intro z i
        change Sum.elim _ _ (finSumFinEquiv.symm i) = Sum.elim c.lab d.lab (finSumFinEquiv.symm i) z
        generalize finSumFinEquiv.symm i = j
        cases j <;> rfl)).trans (normalized_add _ _)) (by
    rintro c d ⟨e,hp,hq,hl⟩
    exact normalized_congr (c := c.fam) (d := d.fam) e hp hq hl) (by
    intro H
    exact (norm_at H.fam 0).trans ((Std.cls_htpy (normalize H.fam)).trans (norm_at H.fam 1).symm)) (by
    intro c h
    exact normalized_degen (c := c.fam) h))

omit [BottData 𝕜] in
@[simp] theorem inverse_mk (c : Cyc 𝕜 G X V) : inverse (KC.mk c) = (normalize c.fam).cls :=
  KC.lift_mk _ _ _

omit [BottData 𝕜] in
theorem inverse_cls (c : Fam 𝕜 G X V ι) : inverse c.cls = (normalize c).cls := by
  let e := Fintype.equivFin ι
  rw [← Fam.mk_toCyc c e,inverse_mk]
  symm
  exact normalized_congr (c := c) (d := (c.toCyc e).fam) e
    (fun z i j => (Fam.toCyc_p_apply c e z i j).symm)
    (fun z i j => (Fam.toCyc_q_apply c e z i j).symm)
    (fun z i => (Fam.toCyc_lab_apply c e z i).symm)

end Bost.Spec
