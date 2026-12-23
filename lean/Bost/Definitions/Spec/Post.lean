module

public import Definitions.Spec.Universal

@[expose] public section

open scoped unitInterval Topology

noncomputable section

namespace Bost.Spec

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open ContinuousMap

open scoped Topology.Homotopy

variable {N : Type} [Fintype N]

section

variable {U U' : Type*} [TopologicalSpace U] [TopologicalSpace U'] {u : U} {v : U'}

def post (f : U → U') (hf : Continuous f) (e : f u = v) (p : Ω^ N U u) : Ω^ N U' v :=
  ⟨⟨fun x => f (p x),hf.comp p.val.continuous⟩,fun x hx => (congrArg f (p.property x hx)).trans e⟩

def onPi (N : Type) (f : U → U') (hf : Continuous f) (e : f u = v) :
    HomotopyGroup N U u → HomotopyGroup N U' v :=
  Quotient.map (post f hf e) (by
    rintro p q ⟨H⟩
    exact ⟨⟨⟨⟨fun z => f (H z), hf.comp H.continuous⟩,
      fun x => congrArg f (H.apply_zero x), fun x => congrArg f (H.apply_one x)⟩,
      fun t x hx => congrArg f (H.prop' t x hx)⟩⟩)

end

end Bost.Spec
