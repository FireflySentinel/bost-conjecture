module

public import Bost.KK.External.TensorOpNorm
public import Bost.Analytic.HilbertModuleCompactSeparable

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap Filter
open scoped CStarAlgebra Topology

namespace Bost.KK.External.TensorModel

universe u

variable {B N L₀ : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra L₀]
  {M : HilbertModule.{0,u,u} ℂ B}
  {e : ModuleEmbedding (N := N) (L₀ := L₀) M} (o : OperatorEmbedding e)

local notation "H" => hilb e


local instance : PartialOrder N := CStarAlgebra.spectralOrder N
local instance : StarOrderedRing N := CStarAlgebra.spectralOrderedRing N

theorem rankOne_tmul (v w : M.V) (a b : N) :
    (H).rankOne (tmul e v a) (tmul e w b) = (amp o (M.adjointableRankOne v w)).val * (lmul e (a*star b)).val :=
  ext_tmul e fun z n => by
    change (H).right ((H).inner (tmul e w b) (tmul e z n)) (tmul e v a) =
      ampOp o (M.adjointableRankOne v w) (lmulOp e (a*star b) (tmul e z n))
    have hh := inner_tmul e w z b n
    rw [hh]
    change (H).right (minimalElementary (M.inner w z) (star b*n)) (tmul e v a) = _
    exact (right_tmul e v a (star b*n) (M.inner w z)).trans (by
      rw [lmulOp_tmul,ampOp_tmul,mul_assoc]
      rfl)

theorem amp_rankOne_mul_lmul_mem_compact (v w : M.V) (c : N) :
    (amp o (M.adjointableRankOne v w)).val * (lmul e c).val ∈ (H).compactOperators := by
  let S : Set N := {c | (amp o (M.adjointableRankOne v w)).val * (lmul e c).val ∈ (H).compactOperators}
  have hS : IsClosed S := (H).isClosed_compactOperators.preimage
    ((ContinuousLinearMap.mul ℂ _ (amp o (M.adjointableRankOne v w)).val).continuous.comp (lmulCLM e).continuous)
  have hmem (a b : N) : a * star b ∈ S := by
    change (amp o (M.adjointableRankOne v w)).val * (lmul e (a*star b)).val ∈ (H).compactOperators
    rw [← rankOne_tmul]
    exact (H).rankOne_mem_compact _ _
  have hu := CStarAlgebra.increasingApproximateUnit N
  have := hu.toIsApproximateUnit.neBot
  refine hS.mem_of_tendsto (hu.tendsto_mul_left c) ?_
  filter_upwards [hu.eventually_nonneg] with u hu0
  obtain ⟨s,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hu0
  have h := hmem (c*star s) (star s)
  rwa [star_star,mul_assoc] at h

theorem amp_mul_lmul_mem_compact {T : M.adjointable} (hT : T.val ∈ M.compactOperators) (n : N) :
    (amp o T).val * (lmul e n).val ∈ (H).compactOperators :=
  M.mapsTo_compact_of_adjointable (H)
    (((ContinuousLinearMap.mul ℂ _).flip (lmul e n).val).comp (ampCLM o))
    (fun v w => amp_rankOne_mul_lmul_mem_compact o v w n) hT

end Bost.KK.External.TensorModel
