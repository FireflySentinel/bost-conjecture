module

public import Definitions.Spec.Cube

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

def interleave (ι κ : Type) := Equiv.sumSumSumComm ι κ ι κ

end Bost.Spec
