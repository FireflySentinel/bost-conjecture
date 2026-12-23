module

public import Definitions.Telescope.Tensor

@[expose] public section

noncomputable section

open scoped Classical unitInterval Topology Topology.Homotopy

open Topology ContinuousMap

namespace Bost.Telescope

open Spec Strict

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]

def Width (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] : ℕ → Type
  | 0 => Unit
  | a+1 => Next 𝕜 (Width 𝕜 a) ⊕ Next 𝕜 (Width 𝕜 a)

instance widthFinite (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (a : ℕ) : Fintype (Width 𝕜 a) := by
  induction a with
  | zero => change Fintype Unit; infer_instance
  | succ a ih =>
    letI : Fintype (Width 𝕜 a) := ih
    change Fintype (Next 𝕜 (Width 𝕜 a) ⊕ Next 𝕜 (Width 𝕜 a))
    infer_instance

instance widthDec (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (a : ℕ) : DecidableEq (Width 𝕜 a) := by
  induction a with
  | zero => change DecidableEq Unit; infer_instance
  | succ a ih =>
    letI : DecidableEq (Width 𝕜 a) := ih
    change DecidableEq (Next 𝕜 (Width 𝕜 a) ⊕ Next 𝕜 (Width 𝕜 a))
    infer_instance

def fit {ι κ : Type} [Fintype ι] [Fintype κ] (h : Fintype.card ι ≤ Fintype.card κ) :
    ι ⊕ Fin (Fintype.card κ - Fintype.card ι) ≃ κ :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le h])

end Bost.Telescope
