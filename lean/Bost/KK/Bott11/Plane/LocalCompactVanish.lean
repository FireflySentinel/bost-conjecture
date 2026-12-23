module

public import Bost.KK.Bott11.Plane.LocalCompact
public import Bost.KK.Bott11.Plane.Approx
public import Bost.KK.Bott11.Plane.RealForm

@[expose] public section
noncomputable section
open scoped ENNReal BoundedContinuousFunction ContDiff
open Set Filter ContinuousLinearMap

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

def multiplierCLM : (Euc →ᵇ ℂ) →L[ℂ] (H →L[ℂ] H) :=
  multiplierHom.toLinearMap.mkContinuous 1 fun s => (multiplier_norm s).trans_eq (one_mul _).symm

theorem local_compact_freq (f s : Euc →ᵇ ℂ) (hf : HasCompactSupport f) (hs : Vanishes s) :
    IsCompactOperator (mulOp f * multiplier s) := by
  let K : Set (Euc →ᵇ ℂ) := {s | IsCompactOperator (mulOp f * multiplier s)}
  have hK : IsClosed K := isClosed_setOfPred_isCompactOperator.preimage (show Continuous (fun s => mulOp f * multiplierCLM s) by fun_prop)
  apply hK.closure_subset
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨g,hg1,hg2,hg3⟩ := vanishes_approx s hs (ε/2) (half_pos hε)
  exact ⟨g,local_compact_smooth g hg1 f hf hg2,by rw [dist_eq_norm]; exact hg3.trans_lt (half_lt_self hε)⟩

theorem local_compact_vanish (f s : Euc →ᵇ ℂ) (hf : Vanishes f) (hs : Vanishes s) :
    IsCompactOperator (mulOp f * multiplier s) := by
  let K : Set (Euc →ᵇ ℂ) := {f | IsCompactOperator (mulOp f * multiplier s)}
  have hK : IsClosed K := isClosed_setOfPred_isCompactOperator.preimage (show Continuous (fun f => mulOpCLM f * multiplier s) by fun_prop)
  apply hK.closure_subset
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨g,hg1,_,hg3⟩ := vanishes_approx f hf (ε/2) (half_pos hε)
  exact ⟨g,local_compact_freq g s hg1 hs,by rw [dist_eq_norm]; exact hg3.trans_lt (half_lt_self hε)⟩

variable (𝕜 : Type*) [RCLike 𝕜]

theorem complexFunction_vanishes (f : Euc →ᵇ 𝕜) (hf : Vanishes f) : Vanishes (complexFunction 𝕜 f) := by
  intro ε hε
  obtain ⟨R,hR,h⟩ := hf ε hε
  exact ⟨R,hR,fun x hx => by change ‖frontScalar 𝕜 (f x)‖ ≤ _; rw [frontScalar_norm]; exact h x hx⟩

theorem qCoord_local_compact (a : ℝ) (ha : 0 < a) (f : Euc →ᵇ 𝕜) (hf : Vanishes f) : IsCompactOperator (mulOp f * qCoord 𝕜 a ha) := by
  have h (x : EucL2 𝕜) : (mulOp f * qCoord 𝕜 a ha) x = back 𝕜 ((mulOp (complexFunction 𝕜 f) * qOp a ha) (front 𝕜 x)) := by
    have he : front 𝕜 ((mulOp f * qCoord 𝕜 a ha) x) = (mulOp (complexFunction 𝕜 f) * qOp a ha) (front 𝕜 x) := by
      change front 𝕜 (mulOp f (qCoord 𝕜 a ha x)) = _
      rw [front_mulOp,qCoord_front]
      rfl
    rw [← he,back_front]
  convert ((local_compact_vanish (complexFunction 𝕜 f) (qSymbol a ha) (complexFunction_vanishes 𝕜 f hf) (qSymbol_vanishes a ha)).comp_clm (front 𝕜)).clm_comp (back 𝕜) using 1
  funext x
  exact h x

theorem rCoord_local_compact (a : ℝ) (ha : 0 < a) (j : Fin 2) (f : Euc →ᵇ 𝕜) (hf : Vanishes f) : IsCompactOperator (mulOp f * rCoord 𝕜 a ha j) := by
  have h (x : EucL2 𝕜) : (mulOp f * rCoord 𝕜 a ha j) x = back 𝕜 ((mulOp (complexFunction 𝕜 f) * rOp a ha j) (front 𝕜 x)) := by
    have he : front 𝕜 ((mulOp f * rCoord 𝕜 a ha j) x) = (mulOp (complexFunction 𝕜 f) * rOp a ha j) (front 𝕜 x) := by
      change front 𝕜 (mulOp f (rCoord 𝕜 a ha j x)) = _
      rw [front_mulOp,rCoord_front]
      rfl
    rw [← he,back_front]
  convert ((local_compact_vanish (complexFunction 𝕜 f) (rSymbol a ha j) (complexFunction_vanishes 𝕜 f hf) (rSymbol_vanishes a ha j)).comp_clm (front 𝕜)).clm_comp (back 𝕜) using 1
  funext x
  exact h x

end Bost.KK.Bott11.Plane
