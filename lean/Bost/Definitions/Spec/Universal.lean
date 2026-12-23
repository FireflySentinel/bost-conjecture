module

public import Definitions.BottInst
public import Definitions.Spec.Chart
public import Definitions.Spec.Join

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

open scoped Classical

instance (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) (a : ℕ) :
    Nonempty (axis 𝕜 j (a+1)) := ⟨(Sum.inr (Sum.inr ()) : axis 𝕜 j a ⊕ B 𝕜)⟩

end Bost.Spec
