module

public import Bost.Criterion.Universal.CompactRankDensity

@[expose] public noncomputable section
open ContinuousLinearMap TopologicalSpace

namespace Bost.Criterion.Universal

open Analytic Statement KK

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action)
  [SeparableSpace E.hilbert.V]


local notation "M" => E.hilbert
local notation "K" => compact E

theorem compactModule_countablyGenerated : (M).CountablyGenerated := by
  let x := denseSeq (M).V
  let S := Submodule.span 𝕜 {z : (M).V | ∃ (n : ℕ) (b : X.alg.carrier), (M).right b (x n)=z}
  have hright (b : X.alg.carrier) (v : (M).V) : (M).right b v ∈ S.topologicalClosure := by
    change (M).right b v ∈ (S.topologicalClosure : Set (M).V)
    rw [Submodule.topologicalClosure_coe]
    exact map_mem_closure (f := (M).right b) ((M).right b).continuous (denseRange_denseSeq _ v)
      (fun _ h => by
        rcases h with ⟨n,rfl⟩
        exact Submodule.subset_span ⟨n,b,rfl⟩)
  have hcompact (a : K) (y : (M).V) : a.val.val y ∈ S.topologicalClosure := by
    let L := (ContinuousLinearMap.apply 𝕜 (M).V y).comp
      ((M).adjointable.toSubmodule.subtypeL.comp (compact E).toNonUnitalSubalgebra.toSubmodule.subtypeL)
    have hspan : Submodule.span 𝕜 (Set.range fun p : (M).V × (M).V => compactRankOne E p.1 p.2) ≤
        S.topologicalClosure.comap L.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨v,w⟩,rfl⟩
      exact hright ((M).inner w y) v
    exact closure_minimal hspan (S.isClosed_topologicalClosure.preimage L.continuous) (compactRankOne_dense E a)
  refine ⟨x,fun v => ?_⟩
  change v ∈ S.topologicalClosure
  exact closure_minimal (fun _ hz => by obtain ⟨a,rfl⟩ := hz; exact hcompact a v)
    S.isClosed_topologicalClosure (compact_action_dense E v)

end Bost.Criterion.Universal
