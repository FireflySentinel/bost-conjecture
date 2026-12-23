module

public import Definitions.Spec.Structure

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


variable [BottData 𝕜]

def axis (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) : ℕ → Type
  | 0 => Fin (j + (bdim 𝕜 : ℤ) * |j|).toNat
  | a+1 => axis 𝕜 j a ⊕ B 𝕜

end Bost.Spec
