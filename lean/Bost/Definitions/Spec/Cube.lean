module

public import Definitions.Spec.Shear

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

abbrev Euclid (N : Type) := N → ℝ

def expand (r : ℝ) (x : I^N) (i : N) := (2 * (x i : ℝ) - 1) * r

end Bost.Spec
