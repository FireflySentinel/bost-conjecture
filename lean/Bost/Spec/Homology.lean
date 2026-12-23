module

public import Bost.Spec.BarLimit

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open DL ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

open scoped Classical
variable [BottData 𝕜] {j : ℤ}

structure Vertex (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) where
  a : ℕ
  idx : Type
  [finite : Fintype idx]
  [dec : DecidableEq idx]
  value : BarPi 𝕜 G idx (axis 𝕜 j (a+1))
attribute [instance] Vertex.finite Vertex.dec

abbrev generator (a : ℕ) (p : BarPi 𝕜 G ι (axis 𝕜 j (a+1))) :
    FreeAbelianGroup (Vertex 𝕜 G j) := FreeAbelianGroup.of ⟨a,ι,p⟩

inductive Edge (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) :
    FreeAbelianGroup (Vertex 𝕜 G j) → Prop
  | mul (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p q : BarPi 𝕜 G ι (axis 𝕜 j (a+1))) :
      Edge _ _ j (generator a (p*q) - generator a p - generator a q)
  | right (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (p : BarLoop 𝕜 G ι (axis 𝕜 j (a+1))) :
      Edge _ _ j (generator a (barMark (addRight κ p)) - generator a (barMark p))

  | left (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (p : BarLoop 𝕜 G κ (axis 𝕜 j (a+1))) :
      Edge _ _ j (generator a (barMark (addLeft ι p)) - generator a (barMark p))
  | susp (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : BarLoop 𝕜 G ι (axis 𝕜 j (a+1))) :
      Edge _ _ j (generator (j := j) (a+1) (barMark (barSusp p)) - generator a (barMark p))

def Homology (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) :=
  FreeAbelianGroup (Vertex 𝕜 G j) ⧸ AddSubgroup.closure {x | Edge 𝕜 G j x}

instance : AddCommGroup (Homology 𝕜 G j) := by unfold Homology; infer_instance

namespace Homology
def inj (a : ℕ) (p : BarPi 𝕜 G ι (axis 𝕜 j (a+1))) : Homology 𝕜 G j :=
  QuotientAddGroup.mk (generator a p)

theorem edge_zero {x : FreeAbelianGroup (Vertex 𝕜 G j)} (h : Edge 𝕜 G j x) :
    (QuotientAddGroup.mk x : FreeAbelianGroup (Vertex 𝕜 G j) ⧸
      AddSubgroup.closure {x | Edge 𝕜 G j x}) = 0 :=
  (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.subset_closure h)

def cone : BarCocone 𝕜 G j (Homology 𝕜 G j) where
  value := fun a => inj a
  mul := by
    intro a ι _ _ p q
    have h := edge_zero (Edge.mul a p q)
    rw [QuotientAddGroup.mk_sub,QuotientAddGroup.mk_sub,sub_sub,sub_eq_zero] at h
    exact h
  right := by
    intro a ι κ _ _ _ _ p
    have h := edge_zero (Edge.right (κ := κ) a p)
    rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
    exact h
  left := by
    intro a ι κ _ _ _ _ p
    have h := edge_zero (Edge.left (ι := ι) a p)
    rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
    exact h
  susp := by
    intro a ι _ _ p
    have h := edge_zero (Edge.susp a p)
    rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
    exact h

end Homology
end Bost.Spec
