module

public import Bost.Almost.DiracPhaseResolvent

@[expose] public section

noncomputable section
open Set Topology LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

theorem kernelProjection_isSelfAdjoint : IsSelfAdjoint (kernelProjection hT) := by
  let : CompleteSpace (pker T) := (isClosed_pker hT.isClosed).completeSpace_coe
  exact isSelfAdjoint_starProjection (pker T)

theorem res_mul_kernelProjection : res hT * kernelProjection hT = kernelProjection hT := by
  let : CompleteSpace (pker T) := (isClosed_pker hT.isClosed).completeSpace_coe
  apply ContinuousLinearMap.ext
  intro x
  have h : kernelProjection hT x ∈ pker T := ((pker T).orthogonalProjectionOnto x).property
  exact res_on_kernel hT h

theorem kernelProjection_mul_res : kernelProjection hT * res hT = kernelProjection hT := by
  have h := congrArg star (res_mul_kernelProjection hT)
  simpa only [star_mul,(isSelfAdjoint_res hT).star_eq,(kernelProjection_isSelfAdjoint hT).star_eq] using h

theorem kernelProjection_square : kernelProjection hT * kernelProjection hT = kernelProjection hT := by
  let : CompleteSpace (pker T) := (isClosed_pker hT.isClosed).completeSpace_coe
  exact (pker T).isIdempotentElem_starProjection

theorem btr_on_kernel {x : E} (hx : x ∈ pker T) : btr hT x = 0 := by
  have hb := congrArg (fun f : E →L[ℂ] E => f x) (btr_mul_btr hT)
  change btr hT (btr hT x) = x-res hT x at hb
  rw [res_on_kernel hT hx,sub_self] at hb
  have h := sa_inner' (isSelfAdjoint_btr hT) (btr hT x) x
  rw [hb,inner_zero_left] at h
  exact inner_self_eq_zero.mp h.symm

theorem btr_mul_kernelProjection : btr hT * kernelProjection hT = 0 := by
  let : CompleteSpace (pker T) := (isClosed_pker hT.isClosed).completeSpace_coe
  apply ContinuousLinearMap.ext
  intro x
  have h : kernelProjection hT x ∈ pker T := ((pker T).orthogonalProjectionOnto x).property
  exact btr_on_kernel hT h

theorem kernelProjection_mul_btr : kernelProjection hT * btr hT = 0 := by
  have h := congrArg star (btr_mul_kernelProjection hT)
  simpa only [star_mul,star_zero,(isSelfAdjoint_btr hT).star_eq,(kernelProjection_isSelfAdjoint hT).star_eq] using h

def phaseNormalizer : E →L[ℂ] E :=
  cfc (fun r : ℝ => (Real.sqrt (1-r))⁻¹) (res hT-kernelProjection hT)

theorem phaseNormalizer_identity (h : ‖res hT-kernelProjection hT‖ < 1) :
    (1-(res hT-kernelProjection hT)) * (phaseNormalizer hT * phaseNormalizer hT) = 1 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  let R := res hT-kernelProjection hT
  let f (r : ℝ) := (Real.sqrt (1-r))⁻¹
  have hR : IsSelfAdjoint R := (isSelfAdjoint_res hT).sub (kernelProjection_isSelfAdjoint hT)
  have hpos (r : ℝ) (hr : r ∈ spectrum ℝ R) : 0 < 1-r :=
    sub_pos.mpr ((le_abs_self r).trans_lt (by
      rw [← Real.norm_eq_abs]
      exact (spectrum.norm_le_norm_of_mem hr).trans_lt h))
  have hf : ContinuousOn f (spectrum ℝ R) :=
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
      (fun r hr => (Real.sqrt_pos.2 (hpos r hr)).ne')
  have hg : Continuous (fun r : ℝ => 1-r) := continuous_const.sub continuous_id
  have hID : cfc (fun r : ℝ => 1-r) R = 1-R := by
    calc
      _ = cfc (fun _ : ℝ => (1:ℝ)) R - cfc (fun r : ℝ => r) R :=
        cfc_sub (a := R) (fun _ : ℝ => (1:ℝ)) (fun r => r)
      _ = _ := by rw [cfc_const_one ℝ R,cfc_id' ℝ R hR]
  change (1-R) * (cfc f R * cfc f R) = 1
  rw [← hID,← cfc_mul f f R hf hf,← cfc_mul (fun r => 1-r) (fun r => f r * f r) R
    hg.continuousOn (hf.mul hf),← cfc_const_one ℝ R]
  apply cfc_congr
  intro r hr
  have hpos' := hpos r hr
  have hn : Real.sqrt (1-r) ≠ 0 := (Real.sqrt_pos.2 hpos').ne'
  dsimp only [f]
  rw [← mul_inv,← pow_two,Real.sq_sqrt hpos'.le]
  exact mul_inv_cancel₀ (ne_of_gt hpos')

def phase : E →L[ℂ] E := btr hT * phaseNormalizer hT

theorem phase_isSelfAdjoint : IsSelfAdjoint (phase hT) := by
  have hN : IsSelfAdjoint (phaseNormalizer hT) := cfc_predicate _ _
  have hBR : Commute (btr hT) (res hT-kernelProjection hT) :=
    (commute_btr_res hT).sub_right
      (show Commute (btr hT) (kernelProjection hT) from
        (btr_mul_kernelProjection hT).trans (kernelProjection_mul_btr hT).symm)
  have hBN : Commute (btr hT) (phaseNormalizer hT) := (hBR.symm.cfc_real _).symm
  exact ((isSelfAdjoint_btr hT).commute_iff hN).mp hBN

theorem phase_square (h : ‖res hT-kernelProjection hT‖ < 1) :
    phase hT * phase hT = 1-kernelProjection hT := by
  let P := kernelProjection hT
  let R := res hT - P
  let G := phaseNormalizer hT
  let B := btr hT
  have hBR : Commute B R :=
    (commute_btr_res hT).sub_right (show Commute B P from (btr_mul_kernelProjection hT).trans (kernelProjection_mul_btr hT).symm)
  have hBG : Commute B G := (hBR.symm.cfc_real _).symm
  have hPR : P * R = 0 := by
    dsimp only [R,P]
    rw [mul_sub,kernelProjection_mul_res,kernelProjection_square,sub_self]
  have hPS : P * (1-R) = P := by rw [mul_sub,mul_one,hPR,sub_zero]
  have hG : (1-R)*(G*G) = 1 := phaseNormalizer_identity hT h
  have hPG : P * (G*G) = P := calc
    _ = (P*(1-R))*(G*G) := congrArg (· * (G*G)) hPS.symm
    _ = _ := by rw [mul_assoc,hG,mul_one]
  change (B*G)*(B*G) = 1-P
  rw [← mul_assoc, mul_assoc B G B, ← hBG.eq, ← mul_assoc, mul_assoc (B*B)]
  have hBB : B*B = (1-R)-P := by
    rw [show B*B = 1-res hT from btr_mul_btr hT]
    dsimp only [R]
    abel
  rw [hBB,sub_mul,hG,hPG]

theorem kernelProjection_compact [FiniteDimensional ℂ (pker T)] : IsCompactOperator (kernelProjection hT) := by
  let : CompleteSpace (pker T) := (isClosed_pker hT.isClosed).completeSpace_coe
  let : ProperSpace (pker T) := FiniteDimensional.proper ℂ _
  change IsCompactOperator ((pker T).subtypeL.comp (pker T).orthogonalProjectionOnto)
  have h : IsCompactOperator (⇑((pker T).orthogonalProjectionOnto)) :=
    isCompactOperator_of_locallyCompactSpace_dom ((pker T).orthogonalProjectionOnto)
  exact h.clm_comp ((pker T).subtypeL)

theorem phase_square_defect_compact [FiniteDimensional ℂ (pker T)]
    (h : ‖res hT-kernelProjection hT‖ < 1) :
    IsCompactOperator (phase hT * phase hT - (1 : E →L[ℂ] E)) := by
  rw [phase_square hT h,sub_right_comm (1 : E →L[ℂ] E),sub_self,zero_sub]
  exact (kernelProjection_compact hT).neg

end Bost.Lafforgue.Dirac
