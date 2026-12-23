module

public import Definitions.Coeff.Sphere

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

open Matrix

def pair (e : ι ≃ κ) := Equiv.sumCongr e e

def nextEquiv (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (e : ι ≃ κ) : Next 𝕜 ι ≃ Next 𝕜 κ :=
  (pair e).prodCongr (Equiv.refl _)

def distribute (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (ι κ : Type) :
    Next 𝕜 (ι ⊕ κ) ≃ Next 𝕜 ι ⊕ Next 𝕜 κ :=
  ((interleave ι κ).prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)

end Bost.Telescope
