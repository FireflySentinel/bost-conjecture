module

public import Definitions.Spec.Post

@[expose] public section

open scoped unitInterval Topology

noncomputable section

namespace Bost.Strict

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]


open Spec Matrix

variable [BottData 𝕜]

open ContinuousMap

open scoped Topology.Homotopy

variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

namespace Cyl

def left (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (z : I × (I^(N ⊕ B 𝕜))) : I × (I^N) :=
  (z.1,fun i => z.2 (.inl i))

def right (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (z : I × (I^(N ⊕ B 𝕜))) : Euclid (B 𝕜) :=
  expand 1 (fun i => z.2 (.inr i))

end Cyl

end Bost.Strict
