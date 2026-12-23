module

public import Bost.Spec.Inverse

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix

omit [TopologicalSpace X] [Fintype ι] in
theorem ctrl_base (l : ι ⊕ ι → X) : Ctrl l (base ι (Ell1 G 𝕜)) := by
  rintro (i|i) (j|j) g h
  · exact Ctrl.one (R := 𝕜) (fun i => l (.inl i)) i j g h
  all_goals exact (h rfl).elim

theorem base_mul : base ι (Ell1 G 𝕜) * base ι (Ell1 G 𝕜) = base ι (Ell1 G 𝕜) := by
  simp [base,fromBlocks_multiply]

namespace Std

def extra (a : Std 𝕜 G X V) : Std 𝕜 G X V where
  idx := a.idx
  f := {
    p := fun _ => base a.idx (Ell1 G 𝕜)
    q := fun _ => base a.idx (Ell1 G 𝕜)
    lab := fun i => a.f.lab (Sum.swap i)
    cont_p := continuous_const
    cont_q := continuous_const
    cont_lab := fun _ => a.f.cont_lab _
    idem_p := fun _ => base_mul
    idem_q := fun _ => base_mul
    ctrl_p := fun _ => ctrl_base _
    ctrl_q := fun _ => ctrl_base _
    agree := ⟨∅,isCompact_empty,fun _ _ => rfl⟩ }
  fixed := fun _ => rfl

theorem stabilize (a : Std 𝕜 G X V) :
    (normalize a.f).Iso (a.block a.extra) := by
  let f := Equiv.sumSumSumComm a.idx a.idx a.idx a.idx
  let e := (perm a.idx).trans f.symm
  refine ⟨e,?_,?_,?_⟩
  · intro z i j
    change (normPair a.f).p z i j = fromBlocks (a.f.p z) 0 0 (base a.idx (Ell1 G 𝕜))
      (f (f.symm (perm a.idx i))) (f (f.symm (perm a.idx j)))
    rw [normPair_p,a.fixed,double_base,f.apply_symm_apply,f.apply_symm_apply]
    rfl
  · intro z i j
    change (normPair a.f).q z i j = fromBlocks (a.f.q z) 0 0 (base a.idx (Ell1 G 𝕜))
      (f (f.symm (perm a.idx i))) (f (f.symm (perm a.idx j)))
    rw [a.fixed,f.apply_symm_apply,f.apply_symm_apply]
    have h := double_base (base a.idx (Ell1 G 𝕜))
    rw [← conjugate_formula _ _ base_mul,conjugate_self base_mul] at h
    rw [normPair_q,h]
    rfl
  · rintro z ((i|i)|(i|i)) <;> rfl

theorem cls_normalize (a : Std 𝕜 G X V) : (normalize a.f).cls = a.cls := by
  rw [cls_iso a.stabilize,cls_block,cls_degen (c := a.extra) rfl,add_zero]

theorem hom_ext {A : Type*} [AddCommGroup A] {f g : K 𝕜 G X V →+ A}
    (h : ∀ c : Std 𝕜 G X V, f c.cls = g c.cls) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

variable [BottData 𝕜]

def comparison : K 𝕜 G X V ≃+ KC 𝕜 G X V where
  toFun := eval
  invFun := inverse
  map_add' := map_add _
  left_inv := by
    have h : inverse.comp eval = AddMonoidHom.id (K 𝕜 G X V) := by
      apply hom_ext
      intro c
      rw [AddMonoidHom.comp_apply,eval_cls,inverse_cls,cls_normalize]
      rfl
    exact fun x => DFunLike.congr_fun h x
  right_inv := by
    have h : eval.comp inverse = AddMonoidHom.id (KC 𝕜 G X V) := by
      apply KC.hom_ext
      intro c
      rw [AddMonoidHom.comp_apply,inverse_mk,eval_cls]
      exact (normPair_cls c.fam).trans (Fam.cls_fam _)
    exact fun x => DFunLike.congr_fun h x

end Std
end Bost.Spec
