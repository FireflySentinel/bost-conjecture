module

public import Bost.Spec.Formula

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix

structure Std (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] (V : Type) [TopologicalSpace V] where
  idx : Type
  [finite : Fintype idx]
  [dec : DecidableEq idx]
  f : Fam 𝕜 G X V (idx ⊕ idx)
  fixed : ∀ z, f.q z = base idx (Ell1 G 𝕜)

attribute [instance] Std.finite Std.dec

def normalize (c : Fam 𝕜 G X V ι) : Std 𝕜 G X V :=
  ⟨ι,normPair c,normPair_q c⟩

namespace Std

def at' (c : Std 𝕜 G X (V × I)) (s : I) : Std 𝕜 G X V :=
  ⟨c.idx,c.f.at' s,fun z => c.fixed (z,s)⟩

def block (a : Std 𝕜 G X V) (b : Std 𝕜 G X V) : Std 𝕜 G X V where
  idx := a.idx ⊕ b.idx
  f := (a.f.add b.f).reindex (Equiv.sumSumSumComm a.idx b.idx a.idx b.idx)
  fixed := by
    intro z
    change (fromBlocks (a.f.q z) 0 0 (b.f.q z)).submatrix _ _ = _
    rw [a.fixed,b.fixed]
    unfold base
    rw [← fromBlocks_one (l := a.idx) (m := b.idx)]
    apply Matrix.ext
    rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

def Iso (a b : Std 𝕜 G X V) :=
  ∃ e : (a.idx ⊕ a.idx) ≃ (b.idx ⊕ b.idx),
    (∀ z i j, a.f.p z i j = b.f.p z (e i) (e j)) ∧
    (∀ z i j, a.f.q z i j = b.f.q z (e i) (e j)) ∧
    ∀ z i, a.f.lab i z = b.f.lab (e i) z

abbrev gen (a : Std 𝕜 G X V) : FreeAbelianGroup (Std 𝕜 G X V) := .of a

inductive Relation (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] (V : Type) [TopologicalSpace V] :
    FreeAbelianGroup (Std 𝕜 G X V) → Prop
  | sum (c d : Std 𝕜 G X V) : Relation _ _ _ V (gen (c.block d) - gen c - gen d)
  | iso (c d : Std 𝕜 G X V) (h : c.Iso d) : Relation _ _ _ V (gen c - gen d)
  | htpy (H : Std 𝕜 G X (V × I)) : Relation _ _ _ V (gen (H.at' 0) - gen (H.at' 1))
  | degen (c : Std 𝕜 G X V) (h : c.f.p = c.f.q) : Relation _ _ _ V (gen c)

def K (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] (V : Type) [TopologicalSpace V] :=
  FreeAbelianGroup (Std 𝕜 G X V) ⧸ AddSubgroup.closure {x | Relation 𝕜 G X V x}

instance : AddCommGroup (K 𝕜 G X V) := by unfold K; infer_instance
def cls (c : Std 𝕜 G X V) : K 𝕜 G X V := QuotientAddGroup.mk (gen c)

theorem zero_rel {x : FreeAbelianGroup (Std 𝕜 G X V)} (h : Relation 𝕜 G X V x) :
    (QuotientAddGroup.mk x : FreeAbelianGroup (Std 𝕜 G X V) ⧸
      AddSubgroup.closure {x | Relation 𝕜 G X V x}) = 0 :=
  (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.subset_closure h)

theorem cls_block (a b : Std 𝕜 G X V) : (a.block b).cls = a.cls + b.cls := by
  have h := zero_rel (Relation.sum a b)
  rw [QuotientAddGroup.mk_sub,QuotientAddGroup.mk_sub,sub_sub,sub_eq_zero] at h
  exact h

theorem cls_iso {a b : Std 𝕜 G X V} (he : a.Iso b) : a.cls = b.cls := by
  have h := zero_rel (Relation.iso a b he)
  rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
  exact h

theorem cls_htpy (H : Std 𝕜 G X (V × I)) : (H.at' 0).cls = (H.at' 1).cls := by
  have h := zero_rel (Relation.htpy H)
  rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
  exact h

theorem cls_degen {c : Std 𝕜 G X V} (h : c.f.p = c.f.q) : c.cls = 0 :=
  zero_rel (Relation.degen c h)

variable [BottData 𝕜]

omit [BottData 𝕜] in
theorem respects (x : FreeAbelianGroup (Std 𝕜 G X V)) (h : Relation 𝕜 G X V x) :
    FreeAbelianGroup.lift (fun c => c.f.cls) x = 0 := by
  cases h with
  | sum c d => simp [gen,block,Fam.cls_reindex,Fam.cls_add]
  | iso c d h =>
    obtain ⟨e,hp,hq,hl⟩ := h
    simp [gen,Fam.cls_congr e hp hq hl]
  | htpy H => simp [gen,at',Fam.cls_htpy H.f]
  | degen c h => simp [gen,Fam.cls_degen h]

def eval : K 𝕜 G X V →+ KC 𝕜 G X V :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (fun c => c.f.cls)) (by
    rw [AddSubgroup.closure_le]; exact fun _ h => respects _ h)

omit [BottData 𝕜] in
@[simp] theorem eval_cls (c : Std 𝕜 G X V) : eval c.cls = c.f.cls :=
  (QuotientAddGroup.lift_mk _ _ _).trans (FreeAbelianGroup.lift_apply_of _ _)

end Std
end Bost.Spec
