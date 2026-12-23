module

public import Bost.KK.Bott11.Plane.LocalCompactVanish
public import Bost.KK.Bott11.Plane.Leibniz
public import Bost.KK.Bott11.Plane.ResolventCutoff

@[expose] public section
noncomputable section
open scoped ENNReal BoundedContinuousFunction ContDiff
open Set Filter ContinuousLinearMap

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

theorem compactSupport_vanishes {𝕜 : Type*} [RCLike 𝕜] (f : Euc →ᵇ 𝕜) (hf : HasCompactSupport f) : Vanishes f := by
  intro ε hε
  obtain ⟨R,hR⟩ := hf.isBounded.subset_closedBall (0 : Euc)
  refine ⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x hx => ?_⟩
  have hx' : x ∉ tsupport f := fun h => by
    have h' := hR h
    rw [Metric.mem_closedBall,dist_eq_norm,sub_zero] at h'
    exact (not_lt_of_ge (h'.trans (le_max_left _ _))) hx
  simp [image_eq_zero_of_notMem_tsupport hx',hε.le]

theorem resolvent_commutator_compact (a : ℝ) (ha : 0 < a) (j : Fin 2) (f : SmoothComp) :
    IsCompactOperator (rOp a ha j * mulOp f.value - mulOp f.value * rOp a ha j) := by
  rw [rOp_commutator_identity]
  have hQ (i : Fin 2) : IsCompactOperator (mulOp (derivativeComp i f).value * qOp a ha) := local_compact_freq (derivativeComp i f).value (qSymbol a ha) (derivativeComp i f).compact (qSymbol_vanishes a ha)
  have hR (i k : Fin 2) : IsCompactOperator (mulOp (derivativeComp i f).value * rOp a ha k) := local_compact_freq (derivativeComp i f).value (rSymbol a ha k) (derivativeComp i f).compact (rSymbol_vanishes a ha k)
  have hterm (i : Fin 2) : IsCompactOperator (secondOp a ha i j * mulOp (derivativeComp i f).value * qOp a ha + rOp a ha j * mulOp (derivativeComp i f).value * rOp a ha i) := by
    rw [mul_assoc,mul_assoc]
    exact ((hQ i).clm_comp (secondOp a ha i j)).add ((hR i i).clm_comp (rOp a ha j))
  change _ ∈ compactOperator (RingHom.id ℂ) H H
  exact Submodule.add_mem _ (hQ j) (Submodule.sum_mem _ fun i _ => hterm i)

def commutatorConstant (j : Fin 2) (f : SmoothComp) : ℝ := ‖mulOp (derivativeComp j f).value‖ + ∑ i, 2*‖mulOp (derivativeComp i f).value‖

theorem resolvent_commutator_bound (a : ℝ) (ha : 0 < a) (j : Fin 2) (f : SmoothComp) :
    ‖rOp a ha j * mulOp f.value - mulOp f.value * rOp a ha j‖ ≤ commutatorConstant j f*(a^2)⁻¹ := by
  rw [rOp_commutator_identity]
  have hQ (i : Fin 2) : ‖mulOp (derivativeComp i f).value * qOp a ha‖ ≤ ‖mulOp (derivativeComp i f).value‖*(a^2)⁻¹ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (by simpa [one_div] using qOp_norm a ha) (norm_nonneg _))
  have hS (i : Fin 2) : ‖secondOp a ha i j * mulOp (derivativeComp i f).value * qOp a ha‖ ≤ ‖mulOp (derivativeComp i f).value‖*(a^2)⁻¹ := by
    rw [mul_assoc]
    exact (norm_mul_le _ _).trans ((mul_le_mul (secondOp_norm a ha i j) (hQ i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hR (i : Fin 2) : ‖rOp a ha j * mulOp (derivativeComp i f).value * rOp a ha i‖ ≤ ‖mulOp (derivativeComp i f).value‖*(a^2)⁻¹ := by
    calc
      _ ≤ (‖rOp a ha j‖ * ‖mulOp (derivativeComp i f).value‖) * ‖rOp a ha i‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1/a*‖mulOp (derivativeComp i f).value‖)*(1/a) := mul_le_mul (mul_le_mul_of_nonneg_right (rOp_norm a ha j) (norm_nonneg _)) (rOp_norm a ha i) (norm_nonneg _) (by positivity)
      _ = _ := by simp [div_eq_mul_inv,pow_two]; ring
  unfold commutatorConstant
  rw [add_mul,Finset.sum_mul]
  apply (norm_add_le _ _).trans (add_le_add (hQ j) ?_)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans ((add_le_add (hS i) (hR i)).trans_eq (by ring)))

theorem coord_commutator_smooth (j : Fin 2) (f : SmoothComp) :
    IsCompactOperator (diracCoord j * mulOp f.value - mulOp f.value * diracCoord j) := by
  apply BottResolvent.connection_compact (rFamily j) (rFamily j) (diracCoord j) (diracCoord j) (mulOp f.value) (continuous_rFamily j) (continuous_rFamily j) (cutoff_strong_complex j) (cutoff_strong_complex j) (commutatorConstant j f)
  · intro t
    change ‖rOp (lam t) (lam_pos t) j * mulOp f.value - mulOp f.value * rOp (lam t) (lam_pos t) j‖ ≤ _
    simpa [BottResolvent.scale,lam_sq] using resolvent_commutator_bound (lam t) (lam_pos t) j f
  · intro t
    exact resolvent_commutator_compact (lam t) (lam_pos t) j f

theorem diracCoord_commutator_compact (j : Fin 2) (f : Euc →ᵇ ℂ) (hf : Vanishes f) :
    IsCompactOperator (diracCoord j * mulOp f - mulOp f * diracCoord j) := by
  let K : Set (Euc →ᵇ ℂ) := {g | IsCompactOperator (diracCoord j * mulOp g - mulOp g * diracCoord j)}
  have hK : IsClosed K := isClosed_setOfPred_isCompactOperator.preimage (show Continuous (fun g => diracCoord j * mulOpCLM g - mulOpCLM g * diracCoord j) by fun_prop)
  apply hK.closure_subset
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨g,hg1,hg2,hg3⟩ := vanishes_approx f hf (ε/2) (half_pos hε)
  exact ⟨g,coord_commutator_smooth j ⟨g,hg1,hg2⟩,by rw [dist_eq_norm]; exact hg3.trans_lt (half_lt_self hε)⟩

end Bost.KK.Bott11.Plane
