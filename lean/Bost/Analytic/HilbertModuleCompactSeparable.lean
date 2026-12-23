module

public import Bost.Analytic.KasparovCompactIdeal
public import Bost.LocallyCompact.CompactMultiplierContinuity

@[expose] public section

noncomputable section
open ContinuousLinearMap TopologicalSpace

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] (M : HilbertModule ℂ B)

theorem continuous_adjointableRankOne_pair : Continuous fun p : M.V × M.V => M.adjointableRankOne p.1 p.2 := by
  let F := ContinuousLinearMap.compL ℂ M.V B M.V
  have h : Continuous fun p : M.V × M.V => (M.right.flip p.1).comp (M.innerCLM p.2) :=
    (F.continuous.comp (M.right.flip.continuous.comp continuous_fst)).clm_apply
      (M.pairingCLM.continuous.comp continuous_snd)
  exact h.subtype_mk fun p => (M.adjointableRankOne p.1 p.2).property

theorem compactIdeal_isSeparable [SeparableSpace M.V] : IsSeparable (M.compactIdeal : Set M.adjointable) := by
  have h := (isSeparable_range (M.continuous_adjointableRankOne_pair)).span (R := ℂ) |>.closure
  refine h.mono ?_
  intro x hx
  exact (M.mem_closure_adjointableRankOne x).mpr ((M.mem_compactIdeal x).mp hx)

end Bost.Analytic.HilbertModule
