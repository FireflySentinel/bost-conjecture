module

public import Bost.Amenable.HigsonKasparovDeformationC0Approx

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped ENNReal BoundedContinuousFunction ZeroAtInfty ContDiff

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def multiplierCLM : (E →ᵇ ℂ) →L[ℂ] (L2 E →L[ℂ] L2 E) :=
  multiplierHom.toLinearMap.mkContinuous 1 fun s => (multiplier_norm s).trans_eq (one_mul _).symm

theorem local_compact_freq (f s : E →ᵇ ℂ) (hf : HasCompactSupport f) (hs : Vanishes s) :
    IsCompactOperator (mulOp f * multiplier s) := by
  let K : Set (E →ᵇ ℂ) := {s | IsCompactOperator (mulOp f * multiplier s)}
  have hK : IsClosed K := isClosed_setOfPred_isCompactOperator.preimage
    (show Continuous (fun s => mulOp f * multiplierCLM s) by fun_prop)
  apply hK.closure_subset
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨g,hg1,hg2,hg3⟩ := vanishes_approx s hs (ε/2) (half_pos hε)
  exact ⟨g,local_compact_smooth g hg1 f hf hg2,by rw [dist_eq_norm]; exact hg3.trans_lt (half_lt_self hε)⟩

theorem local_compact_vanish (f s : E →ᵇ ℂ) (hf : Vanishes f) (hs : Vanishes s) :
    IsCompactOperator (mulOp f * multiplier s) := by
  let K : Set (E →ᵇ ℂ) := {f | IsCompactOperator (mulOp f * multiplier s)}
  have hK : IsClosed K := isClosed_setOfPred_isCompactOperator.preimage
    (show Continuous (fun f => mulOpCLM f * multiplier s) by fun_prop)
  apply hK.closure_subset
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨g,hg1,_,hg3⟩ := vanishes_approx f hf (ε/2) (half_pos hε)
  exact ⟨g,local_compact_freq g s hg1 hs,by rw [dist_eq_norm]; exact hg3.trans_lt (half_lt_self hε)⟩

theorem local_compact_c0 (f s : C₀(E,ℂ)) : IsCompactOperator (mulOp f.toBCF * multiplier s.toBCF) :=
  local_compact_vanish _ _ (c0_vanishes f) (c0_vanishes s)

end Bost.Amenable.HigsonKasparov.Deformation
