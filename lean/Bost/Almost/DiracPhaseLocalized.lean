module

public import Bost.Almost.DiracPhaseCompact

@[expose] public noncomputable section

open Set MeasureTheory Filter LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem compact_star {A : E →L[ℂ] E} (hA : IsCompactOperator A) : IsCompactOperator (↑(star A : E →L[ℂ] E) : E → E) := by
  apply isCompactOperator_of_adjoint_mul
  rw [star_star]
  exact isCompactOperator_mul_right hA (star A)

theorem compact_integral_localized {f : ℝ → E →L[ℂ] E} {μ : Measure ℝ} (hf : Integrable f μ)
    (hc : ∀ x, IsCompactOperator (f x)) : IsCompactOperator (↑(∫ x, f x ∂μ) : E → E) := by
  let K := compactOperator (RingHom.id ℂ) E E
  let : IsClosed (K : Set (E →L[ℂ] E)) := isClosed_setOfPred_isCompactOperator
  change (∫ x, f x ∂μ) ∈ K
  apply (Submodule.Quotient.mk_eq_zero K).mp
  change K.mkQL (∫ x, f x ∂μ) = 0
  rw [← K.mkQL.integral_comp_comm hf]
  have hz (x : ℝ) : K.mkQL (f x) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr (hc x)
  simp only [hz, integral_zero]

variable {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

theorem phaseNormalizer_sub_one_factor (hgap : ‖res hT-kernelProjection hT‖ < 1) :
    phaseNormalizer hT - 1 =
      cfc (fun r : ℝ => (Real.sqrt (1-r) * (1+Real.sqrt (1-r)))⁻¹)
        (res hT-kernelProjection hT) * (res hT-kernelProjection hT) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  let R := res hT-kernelProjection hT
  let f (r : ℝ) := (Real.sqrt (1-r))⁻¹
  let g (r : ℝ) := (Real.sqrt (1-r) * (1+Real.sqrt (1-r)))⁻¹
  have hR : IsSelfAdjoint R := (isSelfAdjoint_res hT).sub (kernelProjection_isSelfAdjoint hT)
  have hr (r : ℝ) (hs : r ∈ spectrum ℝ R) : 0 < 1-r :=
    sub_pos.mpr ((le_abs_self r).trans_lt (by rw [← Real.norm_eq_abs]; exact
      (spectrum.norm_le_norm_of_mem hs).trans_lt hgap))
  have hf : ContinuousOn f (spectrum ℝ R) :=
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀ fun r hs =>
      (Real.sqrt_pos.2 (hr r hs)).ne'
  have hg : ContinuousOn g (spectrum ℝ R) := by
    apply ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul
      (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))).continuousOn.inv₀
    intro r hs
    have hp := Real.sqrt_pos.2 (hr r hs)
    exact mul_ne_zero hp.ne' (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hp.le))
  change cfc f R - 1 = cfc g R * R
  calc
    cfc f R - 1 = cfc (fun r => f r-1) R := by
      rw [cfc_sub f (fun _ => (1:ℝ)) R hf continuous_const.continuousOn,cfc_const_one ℝ R]
    _ = cfc (fun r => g r*r) R := by
      apply cfc_congr
      intro r hs
      have hp := Real.sqrt_pos.2 (hr r hs)
      have hq := Real.sq_sqrt (hr r hs).le
      have hq' : Real.sqrt (1-r) * Real.sqrt (1-r) = 1-r := by simpa only [pow_two] using hq
      dsimp only [f,g]
      field_simp [hp.ne',show 1+Real.sqrt (1-r) ≠ 0 from
        ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hp.le)]
      nlinarith
    _ = cfc g R * R := by
      rw [cfc_mul g (fun r => r) R hg continuous_id.continuousOn,cfc_id' ℝ R hR]

theorem phase_sub_btr_mul_compact [FiniteDimensional ℂ (pker T)]
    (hgap : ‖res hT-kernelProjection hT‖ < 1) (Y : E →L[ℂ] E)
    (hY : IsCompactOperator (res hT * Y)) :
    IsCompactOperator ((phase hT-btr hT)*Y) := by
  let R := res hT-kernelProjection hT
  let g (r : ℝ) := (Real.sqrt (1-r) * (1+Real.sqrt (1-r)))⁻¹
  have hRY : IsCompactOperator (R*Y) := by
    dsimp only [R]
    rw [sub_mul]
    exact hY.sub (isCompactOperator_mul_right (kernelProjection_compact hT) Y)
  have h : (phase hT-btr hT)*Y = btr hT*(cfc g R*(R*Y)) := by
    have he : phase hT-btr hT = btr hT*(phaseNormalizer hT-1) := by
      rw [phase,mul_sub,mul_one]
    rw [he,phaseNormalizer_sub_one_factor hT hgap]
    simp only [mul_assoc]
    rfl
  rw [h]
  exact isCompactOperator_mul_left _ (isCompactOperator_mul_left _ hRY)

theorem compact_rlam_mul (Y : E →L[ℂ] E) (hY : IsCompactOperator (res hT * Y)) (t : ℝ) :
    IsCompactOperator (rlam hT t * Y) := by
  have h := compact_star hY
  rw [star_mul,(isSelfAdjoint_res hT).star_eq] at h
  have h' := compact_star (compact_mul_rlam hT h t)
  rw [star_mul,star_star,(isSelfAdjoint_rlam hT t).star_eq] at h'
  exact h'

theorem compact_glam_mul (Y : E →L[ℂ] E) (hY : IsCompactOperator (res hT * Y)) (t : ℝ) :
    IsCompactOperator (glam hT t * Y) := by
  have h := compact_star hY
  rw [star_mul,(isSelfAdjoint_res hT).star_eq] at h
  have h' := compact_star (compact_mul_glam hT h t)
  rw [star_mul,star_star,(isSelfAdjoint_glam hT t).star_eq] at h'
  exact h'

variable {T₁ T₂ : E →ₗ.[ℂ] E} (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂) (Z : E →L[ℂ] E)
  (hDom : ∀ x ∈ T₁.domain, x ∈ T₂.domain)
  (hDiff : ∀ x ∈ T₁.domain, tot T₂ x - tot T₁ x = Z x)

include hDom hDiff in
theorem btr_boundedPerturbation_mul_compact (Y : E →L[ℂ] E)
    (hY : IsCompactOperator (res h₁ * Y)) :
    IsCompactOperator ((btr h₂ - btr h₁) * Y) := by
  let J : E →L[ℂ] E := 1
  have hJ : ∀ x ∈ T₁.domain, J x ∈ T₂.domain := hDom
  have hZ : ∀ x ∈ T₁.domain, tot T₂ (J x)-J (tot T₁ x) = Z x := hDiff
  let F (t : ℝ) := glam h₂ t-glam h₁ t
  have hInt : Integrable F := by
    have h := integrable_glam_intertwine h₁ h₂ hJ hZ
    simpa only [J,mul_one,one_mul] using h
  have hEq (t : ℝ) : F t =
      ((1+t^2 : ℝ) : ℂ) • (rlam h₂ t*Z*rlam h₁ t) - glam h₂ t*Z*glam h₁ t := by
    have h := glam_intertwine h₁ h₂ hJ hZ t
    simpa only [F,J,mul_one,one_mul] using h
  have hC (t : ℝ) : IsCompactOperator (F t * Y) := by
    rw [hEq,sub_mul,smul_mul_assoc]
    simp only [mul_assoc]
    exact ((isCompactOperator_mul_left (rlam h₂ t) (isCompactOperator_mul_left Z (compact_rlam_mul h₁ Y hY t))).smul _).sub
      (isCompactOperator_mul_left (glam h₂ t) (isCompactOperator_mul_left Z (compact_glam_mul h₁ Y hY t)))
  let A := E →L[ℂ] E
  let L : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip Y
  have hInt' : Integrable (fun t => F t*Y) := L.integrable_comp hInt
  have hi := compact_integral_localized (μ := volume.restrict (Ioi (0:ℝ))) hInt'.integrableOn hC
  have hI : (∫ t in Ioi (0:ℝ),F t) = (Real.pi/2) • (btr h₂-btr h₁) := by
    have h := btr_intertwine_integral h₁ h₂ hJ hZ
    simpa only [F,J,mul_one,one_mul] using h
  have he : (∫ t in Ioi (0:ℝ),F t*Y) = (Real.pi/2) • ((btr h₂-btr h₁)*Y) := by
    change ∫ t in Ioi (0:ℝ),L (F t) = _
    rw [L.integral_comp_comm hInt.integrableOn,hI,_root_.map_smul]
    rfl
  rw [he] at hi
  have hp : Real.pi/2 ≠ 0 := by positivity
  have h := hi.smul (Real.pi/2)⁻¹
  change IsCompactOperator (((Real.pi / 2)⁻¹ • ((Real.pi / 2) • ((btr h₂-btr h₁)*Y))) : E →L[ℂ] E) at h
  rwa [inv_smul_smul₀ hp] at h

end Bost.Lafforgue.Dirac
