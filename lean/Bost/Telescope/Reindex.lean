import Bost.OrHom.Permutation

/-! # Finite sums and coordinate bijections -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]

open Matrix

def coordinates (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (e : ι ≃ κ) :
    Rename 𝕜 G κ ι where
  e := Equiv.sumCongr e.symm e.symm
  base_eq := by
    rintro (i|i) (k|k) <;> simp [base,Matrix.one_apply]

def change (e : ι ≃ κ) (p : Idems 𝕜 G X ι) : Idems 𝕜 G X κ :=
  (coordinates 𝕜 G e).apply p

omit [BottData 𝕜] [Nonempty X] [TopologicalSpace X] in
theorem change_idle (e : ι ≃ κ) (x : X) :
    change e (idle 𝕜 G ι x) = idle 𝕜 G κ x :=
  Subtype.ext (Prod.ext rfl (Matrix.ext fun i k => ((coordinates 𝕜 G e).base_eq i k).symm))

omit [BottData 𝕜] [TopologicalSpace X] [Nonempty X] in
theorem change_sum (e : ι ≃ κ) (f : α ≃ τ) (p : Idems 𝕜 G X ι) (q : Idems 𝕜 G X α) :
    change (Equiv.sumCongr e f) (block p q) = block (change e p) (change f q) := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    rcases i with (i|i)|(i|i) <;> rfl
  · apply Matrix.ext
    rintro ((i|i)|(i|i)) ((k|k)|(k|k)) <;> rfl

omit [BottData 𝕜] [Nonempty X] [TopologicalSpace X] in
theorem block_idle (x : X) : block (idle 𝕜 G ι x) (idle 𝕜 G κ x) = idle 𝕜 G (ι ⊕ κ) x := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · funext i
    rcases i with (i|i)|(i|i) <;> rfl
  · exact congrArg (fun p => p.val.2) (block_base (G:=G) (𝕜:=𝕜) (X:=Pt) (ι:=ι) (κ:=κ))

omit [BottData 𝕜] [TopologicalSpace X] [Nonempty X] in
theorem change_swap (p : Idems 𝕜 G X ι) (q : Idems 𝕜 G X κ) :
    change (Equiv.sumComm ι κ) (block p q) = block q p := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    rcases i with (i|i)|(i|i) <;> rfl
  · apply Matrix.ext
    rintro ((i|i)|(i|i)) ((k|k)|(k|k)) <;> rfl

omit [BottData 𝕜] [TopologicalSpace X] [Nonempty X] in
theorem change_assoc (p : Idems 𝕜 G X ι) (q : Idems 𝕜 G X κ) (r : Idems 𝕜 G X α) :
    change (Equiv.sumAssoc ι κ α).symm (block p (block q r)) = block (block p q) r := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    rcases i with ((i|i)|i)|((i|i)|i) <;> rfl
  · apply Matrix.ext
    rintro (((i|i)|i)|((i|i)|i)) (((k|k)|k)|((k|k)|k)) <;> rfl

omit [BottData 𝕜] [Nonempty X] [TopologicalSpace X] in
theorem change_empty (p : Idems 𝕜 G X ι) (x : X) :
    change (Equiv.sumEmpty ι Empty) (block p (idle 𝕜 G Empty x)) = p := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    rcases i with i|i <;> rfl
  · apply Matrix.ext
    rintro (i|i) (k|k) <;> rfl

end Bost.Telescope
