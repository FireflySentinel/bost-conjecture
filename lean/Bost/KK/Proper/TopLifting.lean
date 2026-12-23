module

public import Bost.KK.Proper.Top
public import Bost.KK.Proper.Lifting

@[expose] public noncomputable section

namespace Bost.KK.Proper

open Analytic Orbit MeyerNest CategoryTheory CategoryTheory.Limits

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {𝕜 : Type} [RCLike 𝕜] {A B W N : Obj.{u} 𝕜 G}

open Analytic.Approximation Criterion.Haar

variable (S : Type u) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

attribute [local instance] Top.group

theorem top_lift_stage (T : Sequence A)
    (hs : ∀ U : CompactOpenStage G, ∃ m, T.SplitAfter (restrictions U) m)
    (x : Top.space S A) : ∃ (n : ℕ) (y : Top.space S (T.X n)), Top.map S (T.e n) y = x := by
  refine Top.induction (P := fun a => ∃ (n : ℕ) (y : Top.space S (T.X n)),
    Top.map S (T.e n) y = a) ?_ x
  intro Z b
  have hz : Sequential (spaceObj 𝕜 Z) := space_local S Z
  obtain ⟨n,a,ha⟩ := lift_stage T hs (Sequential.susp hz) b
  exact ⟨n,Top.stage Z _ a,by rw [Top.map_stage,ha]⟩

end Bost.KK.Proper
