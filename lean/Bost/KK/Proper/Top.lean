module

public import Bost.KK.Proper.Finite
public import Bost.Criterion.Haar.Detection

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open Set Topology TopologicalSpace CategoryTheory

namespace Bost.KK.Proper

open Analytic Statement LocallyCompact Criterion.Haar

universe u v



variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

open Orbit

variable {𝕜 : Type} [RCLike 𝕜] [T2Space G]
    (S : Type u) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]

def entire (𝕜 : Type) [RCLike 𝕜] (Z : CocompactSubspace G S) :
    EquivHom (ideal 𝕜 (⊤ : SubMulAction G Z)) (spaceObj 𝕜 Z) where
  toHom := Stages.incl (A := functions 𝕜 G Z) (Proper.stage 𝕜 ⊤)
  equivariant _ _ := rfl

omit [SecondCountableTopology G] [T2Space G] in
theorem entire_bijective (Z : CocompactSubspace G S) :
    Function.Bijective (entire S 𝕜 Z).toHom := by
  constructor
  · exact fun _ _ h => Subtype.ext h
  · intro a
    refine ⟨(⟨a,?_⟩ : supported 𝕜 (⊤ : SubMulAction G Z)), rfl⟩
    intro y hy
    exact (hy trivial).elim

variable [ProperSMul G S]

theorem space_local (Z : CocompactSubspace G S) : Sequential (spaceObj 𝕜 Z) := by
  obtain ⟨K,hK,h⟩ := Z.exists_isCompact_cover
  intro X r hr
  exact Sequential.iso (cocompact_local 𝕜 K hK h)
    (MeyerNest.KKCone.isoOfBijective (entire S 𝕜 Z) (entire_bijective S Z)) hr

end Bost.KK.Proper
