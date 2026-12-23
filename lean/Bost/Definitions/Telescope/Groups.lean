module

public import Definitions.Telescope.Width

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

open GenLoop

variable {A : Type*} [AddCommGroup A]

instance nontrivialAxis (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    (j : ℤ) (a : ℕ) : Nontrivial (axis 𝕜 j (a+1)) := by
  change Nontrivial (axis 𝕜 j a ⊕ (Fin (BottData.d 𝕜) ⊕ Unit))
  exact ⟨⟨.inr (.inl 0),.inr (.inr ()),by simp⟩⟩

variable [NeZero (BottData.d 𝕜)]

end Bost.Telescope
