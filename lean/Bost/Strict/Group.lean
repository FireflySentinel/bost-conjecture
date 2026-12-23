module

public import Bost.Strict.Join

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc
variable [BottData 𝕜]

open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

open scoped Classical
structure Node (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) where
  a : ℕ
  idx : Type
  [finite : Fintype idx]
  [dec : DecidableEq idx]
  value : CPi 𝕜 G idx (axis 𝕜 j (a+1))
attribute [instance] Node.finite Node.dec

abbrev gen (a : ℕ) (p : SPi 𝕜 G ι (axis 𝕜 j (a+1))) :
    FreeAbelianGroup (Node 𝕜 G j) := FreeAbelianGroup.of ⟨a,ι,packPi p⟩

inductive Link (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) :
    FreeAbelianGroup (Node 𝕜 G j) → Prop
  | mul (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p q : SPi 𝕜 G ι (axis 𝕜 j (a+1))) :
      Link _ _ j (gen a (p*q) - gen a p - gen a q)
  | right (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1))) (q : Loops 𝕜 G (EFin G) κ (axis 𝕜 j (a+1)))
      (h : ∀ x, (q x).val.2 = base κ _) :
      Link _ _ j (gen a (smark (padR p q h)) - gen a (smark p))
  | left (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1))) (q : Loops 𝕜 G (EFin G) κ (axis 𝕜 j (a+1)))
      (h : ∀ x, (q x).val.2 = base κ _) :
      Link _ _ j (gen a (smark (padL q p h)) - gen a (smark p))
  | iso (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1))) (q : SLoop 𝕜 G κ (axis 𝕜 j (a+1)))
      (h : Stage.Iso (dropS p) (dropS q)) :
      Link _ _ j (gen a (smark p) - gen a (smark q))
  | susp (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1))) :
      Link _ _ j (gen (j := j) (a+1) (smark (suspS p)) - gen a (smark p))

def GroupAt (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) :=
  FreeAbelianGroup (Node 𝕜 G j) ⧸ AddSubgroup.closure {x | Link 𝕜 G j x}

instance : AddCommGroup (GroupAt 𝕜 G j) := by unfold GroupAt; infer_instance

def inS (a : ℕ) (p : SPi 𝕜 G ι (axis 𝕜 j (a+1))) : GroupAt 𝕜 G j :=
  QuotientAddGroup.mk (gen a p)

theorem link_zero {x : FreeAbelianGroup (Node 𝕜 G j)} (h : Link 𝕜 G j x) :
    (QuotientAddGroup.mk x : FreeAbelianGroup (Node 𝕜 G j) ⧸
      AddSubgroup.closure {x | Link 𝕜 G j x}) = 0 :=
  (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.subset_closure h)

end Bost.Strict
