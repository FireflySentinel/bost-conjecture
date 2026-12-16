import Bost.OrHom.Permutation

/-! # The equivariant homology groups of the periodic coefficient system -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.OrHom
open Spec Strict
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}

structure Term (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Nonempty X] (j : ℤ) where
  a : ℕ
  idx : Type
  [finite : Fintype idx]
  [dec : DecidableEq idx]
  value : OrbitPi 𝕜 G X idx (axis 𝕜 j (a+1))
attribute [instance] Term.finite Term.dec

abbrev symbol (a : ℕ) (p : OrbitPi 𝕜 G X ι (axis 𝕜 j (a+1))) :
    FreeAbelianGroup (Term 𝕜 G X j) := FreeAbelianGroup.of ⟨a,ι,p⟩

inductive Relation (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Nonempty X] (j : ℤ) :
    FreeAbelianGroup (Term 𝕜 G X j) → Prop
  | mul (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p q : OrbitPi 𝕜 G X ι (axis 𝕜 j (a+1))) :
      Relation _ _ _ j (symbol a (p*q) - symbol a p - symbol a q)
  | padR (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))) :
      Relation _ _ _ j (symbol a (cls (right κ p)) - symbol a (cls p))
  | padL (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))) :
      Relation _ _ _ j (symbol a (cls (left κ p)) - symbol a (cls p))
  | bott (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))) :
      Relation _ _ _ j (symbol (j:=j) (a+1) (cls (susp p)) - symbol a (cls p))

def H (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Nonempty X] (j : ℤ) :=
  FreeAbelianGroup (Term 𝕜 G X j) ⧸ AddSubgroup.closure {x | Relation 𝕜 G X j x}

instance : AddCommGroup (H 𝕜 G X j) := by unfold H; infer_instance

def level (a : ℕ) (p : OrbitPi 𝕜 G X ι (axis 𝕜 j (a+1))) : H 𝕜 G X j :=
  QuotientAddGroup.mk (symbol a p)

theorem rel_zero {x : FreeAbelianGroup (Term 𝕜 G X j)} (h : Relation 𝕜 G X j x) :
    (QuotientAddGroup.mk x : FreeAbelianGroup (Term 𝕜 G X j) ⧸
      AddSubgroup.closure {x | Relation 𝕜 G X j x}) = 0 :=
  (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.subset_closure h)

theorem level_mul (a : ℕ) (p q : OrbitPi 𝕜 G X ι (axis 𝕜 j (a+1))) :
    level a (p*q) = level a p + level a q := by
  have h := rel_zero (Relation.mul a p q)
  rw [QuotientAddGroup.mk_sub,QuotientAddGroup.mk_sub,sub_sub,sub_eq_zero] at h
  exact h

theorem level_right (a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))) :
    level a (cls (right κ p)) = level a (cls p) := by
  have h := rel_zero (Relation.padR (κ:=κ) a p)
  rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
  exact h

theorem level_left (a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))) :
    level a (cls (left κ p)) = level a (cls p) := by
  have h := rel_zero (Relation.padL (κ:=κ) a p)
  rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
  exact h

theorem level_rename (a : ℕ) (r : Rename 𝕜 G ι κ) (p : OrbitLoop 𝕜 G X κ (axis 𝕜 j (a+1))) :
    level a (cls (rename r p)) = level a (cls p) := by
  rw [← level_left (κ:=κ) a (rename r p),rename_homotopy,level_right]

theorem level_susp (a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))) :
    level (j:=j) (a+1) (cls (susp p)) = level a (cls p) := by
  have h := rel_zero (Relation.bott a p)
  rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
  exact h

end Bost.OrHom
