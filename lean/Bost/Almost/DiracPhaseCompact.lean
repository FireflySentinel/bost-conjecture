module

public import Bost.Almost.DiracPhase
public import Bost.Almost.DiracCompactIntertwine
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped ContinuousFunctionalCalculus

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem compact_commutator_mul {A B : E →L[ℂ] E} (Y : E →L[ℂ] E)
    (hA : IsCompactOperator (A*Y-Y*A)) (hB : IsCompactOperator (B*Y-Y*B)) :
    IsCompactOperator ((A*B)*Y-Y*(A*B)) := by
  have h : (A*B)*Y-Y*(A*B) = A*(B*Y-Y*B)+(A*Y-Y*A)*B := by noncomm_ring
  rw [h]
  exact (isCompactOperator_mul_left A hB).add (isCompactOperator_mul_right hA B)

theorem cfc_commutator_compact {R : E →L[ℂ] E} (hR : IsSelfAdjoint R) (Y : E →L[ℂ] E)
    (h : IsCompactOperator (R*Y-Y*R)) (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ R)) :
    IsCompactOperator (cfc f R*Y-Y*cfc f R) := by
  rw [cfc_apply f R hR hf]
  let F : C(spectrum ℝ R,ℝ) →⋆ₐ[ℝ] (E →L[ℂ] E) := cfcHom hR
  let K : Set (E →L[ℂ] E) := {U | IsCompactOperator U}
  have hK : IsClosed K := isClosed_setOfPred_isCompactOperator
  let p (g : C(spectrum ℝ R,ℝ)) := IsCompactOperator (F g*Y-Y*F g)
  change p ⟨_,hf.domRestrict⟩
  induction (⟨_,hf.domRestrict⟩ : C(spectrum ℝ R,ℝ)) using ContinuousMap.induction_on_of_compact with
  | const r =>
    change IsCompactOperator (F (algebraMap ℝ _ r)*Y-Y*F (algebraMap ℝ _ r))
    rw [AlgHomClass.commutes, (Algebra.commute_algebraMap_left r Y).eq, sub_self]
    exact isCompactOperator_zero
  | id =>
    change IsCompactOperator (cfcHom hR _ * Y - Y * cfcHom hR _)
    rwa [cfcHom_id]
  | star_id =>
    change IsCompactOperator (cfcHom hR (star _) * Y - Y * cfcHom hR (star _))
    rwa [map_star, cfcHom_id hR, hR.star_eq]
  | add a b ha hb =>
    change IsCompactOperator (F (a+b)*Y-Y*F (a+b))
    rw [_root_.map_add]
    have he : (F a+F b)*Y-Y*(F a+F b) = (F a*Y-Y*F a)+(F b*Y-Y*F b) := by noncomm_ring
    rw [he]
    exact ha.add hb
  | mul a b ha hb =>
    change IsCompactOperator (F (a*b)*Y-Y*F (a*b))
    rw [map_mul]
    exact compact_commutator_mul Y ha hb
  | frequently a ha =>
    have hF : Continuous F := cfcHom_continuous hR
    exact hK.mem_of_frequently_of_tendsto ha ((hF.mul continuous_const).sub
      (continuous_const.mul hF)).continuousAt

variable {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

theorem phase_commutator_compact [FiniteDimensional ℂ (pker T)] (Y : E →L[ℂ] E)
    (hgap : ‖res hT-kernelProjection hT‖ < 1)
    (hB : IsCompactOperator (btr hT*Y-Y*btr hT)) :
    IsCompactOperator (phase hT*Y-Y*phase hT) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim (phase hT*Y-Y*phase hT) 0]
    exact isCompactOperator_zero
  let R := res hT-kernelProjection hT
  let B := btr hT
  have hR : IsSelfAdjoint R := (isSelfAdjoint_res hT).sub (kernelProjection_isSelfAdjoint hT)
  have hBB := compact_commutator_mul Y hB hB
  have hK := kernelProjection_compact hT
  have hComm : IsCompactOperator (R*Y-Y*R) := by
    have h : R*Y-Y*R = -(B*B*Y-Y*(B*B)) - (kernelProjection hT*Y-Y*kernelProjection hT) := by
      rw [show B*B = 1-res hT from btr_mul_btr hT]
      dsimp only [R]
      noncomm_ring
    rw [h]
    exact hBB.neg.sub ((isCompactOperator_mul_right hK Y).sub (isCompactOperator_mul_left Y hK))
  have hf : ContinuousOn (fun r : ℝ => (Real.sqrt (1-r))⁻¹) (spectrum ℝ R) :=
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀ fun r hr => by
      have h : r < 1 := (le_abs_self r).trans_lt (by
        rw [← Real.norm_eq_abs]
        exact (spectrum.norm_le_norm_of_mem hr).trans_lt hgap)
      exact (Real.sqrt_pos.2 (sub_pos.2 h)).ne'
  exact compact_commutator_mul Y hB (cfc_commutator_compact hR Y hComm _ hf)

end Bost.Lafforgue.Dirac
