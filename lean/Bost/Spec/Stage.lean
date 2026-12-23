module

public import Bost.Spec.Section

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

variable [Center X]

structure Stage (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Center X] (N : Type) where
  idx : Type
  [finite : Fintype idx]
  [dec : DecidableEq idx]
  val : PiN 𝕜 G X idx N

attribute [instance] Stage.finite Stage.dec

namespace Stage

def ofLoop (p : Loops 𝕜 G X ι N) : Stage 𝕜 G X N := ⟨ι,Quotient.mk _ p⟩

abbrev gen (p : Loops 𝕜 G X ι N) : FreeAbelianGroup (Stage 𝕜 G X N) := .of (ofLoop p)

def IsSum (p : Loops 𝕜 G X ι N) (q : Loops 𝕜 G X κ N)
    (u : Loops 𝕜 G X (ι ⊕ κ) N) :=
  let e := Equiv.sumSumSumComm ι κ ι κ
  (∀ x i j, (u x).val.2 i j =
    fromBlocks (p x).val.2 0 0 (q x).val.2 (e i) (e j)) ∧
  (∀ x i, (u x).val.1 i = Sum.elim (p x).val.1 (q x).val.1 (e i))

def Iso (p : Loops 𝕜 G X ι N) (q : Loops 𝕜 G X κ N) :=
  ∃ e : (ι ⊕ ι) ≃ (κ ⊕ κ),
    (∀ x i j, (p x).val.2 i j = (q x).val.2 (e i) (e j)) ∧
    (∀ i j, base ι (Ell1 G 𝕜) i j = base κ (Ell1 G 𝕜) (e i) (e j)) ∧
    (∀ x i, (p x).val.1 i = (q x).val.1 (e i))

inductive Relation (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [Center X] (N : Type) :
    FreeAbelianGroup (Stage 𝕜 G X N) → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (p : Loops 𝕜 G X ι N) (q : Loops 𝕜 G X κ N) (u : Loops 𝕜 G X (ι ⊕ κ) N)
      (h : IsSum p q u) : Relation _ _ _ N (gen u - gen p - gen q)
  | iso {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (p : Loops 𝕜 G X ι N) (q : Loops 𝕜 G X κ N) (h : Iso p q) :
      Relation _ _ _ N (gen p - gen q)
  | degen {ι : Type} [Fintype ι] [DecidableEq ι] (p : Loops 𝕜 G X ι N) (h : ∀ x, (p x).val.2 = base ι _) :
      Relation _ _ _ N (gen p)

def Stable (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [Center X] (N : Type) :=
  FreeAbelianGroup (Stage 𝕜 G X N) ⧸ AddSubgroup.closure {x | Relation 𝕜 G X N x}

instance : AddCommGroup (Stable 𝕜 G X N) := by unfold Stable; infer_instance
def cls (c : Stage 𝕜 G X N) : Stable 𝕜 G X N := QuotientAddGroup.mk (FreeAbelianGroup.of c)

omit [Fintype N] in
theorem zero_rel {x : FreeAbelianGroup (Stage 𝕜 G X N)} (h : Relation 𝕜 G X N x) :
    (QuotientAddGroup.mk x : FreeAbelianGroup (Stage 𝕜 G X N) ⧸
      AddSubgroup.closure {x | Relation 𝕜 G X N x}) = 0 :=
  (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.subset_closure h)

omit [Fintype N] in
theorem cls_sum {p : Loops 𝕜 G X ι N} {q : Loops 𝕜 G X κ N} {u : Loops 𝕜 G X (ι ⊕ κ) N}
    (e : IsSum p q u) : (ofLoop u).cls = (ofLoop p).cls + (ofLoop q).cls := by
  have h := zero_rel (Relation.sum p q u e)
  rw [QuotientAddGroup.mk_sub,QuotientAddGroup.mk_sub,sub_sub,sub_eq_zero] at h
  exact h

omit [Fintype N] in
theorem cls_iso {p : Loops 𝕜 G X ι N} {q : Loops 𝕜 G X κ N}
    (e : Iso p q) : (ofLoop p).cls = (ofLoop q).cls := by
  have h := zero_rel (Relation.iso p q e)
  rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
  exact h

end Stage
end Bost.Spec
