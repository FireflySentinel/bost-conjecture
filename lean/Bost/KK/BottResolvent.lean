module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

open MeasureTheory Filter ContinuousLinearMap Set
open scoped Topology

namespace Bost.KK.BottResolvent

variable {𝕜 : Type*} [RCLike 𝕜]
  {H V : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]

local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V

def scale (t : ℝ) : ℝ := 1 + t^2

theorem scale_pos (t : ℝ) : 0 < scale t := by unfold scale; positivity

def cutoff (R : ℝ → H →L[𝕜] V) (b : ℝ) : H →L[𝕜] V :=
  ((2 / Real.pi : ℝ) : 𝕜) • ∫ t in 0..b, R t

omit [CompleteSpace H] in
theorem cutoff_apply (R : ℝ → H →L[𝕜] V) (hR : Continuous R) (b : ℝ) (x : H) :
    cutoff R b x = ((2/Real.pi : ℝ):𝕜) • ∫ t in 0..b,R t x := by
  rw [cutoff,smul_apply]
  exact congrArg (fun v : V => ((2/Real.pi : ℝ):𝕜) • v)
    ((ContinuousLinearMap.apply 𝕜 V x).intervalIntegral_comp_comm (hR.intervalIntegrable (μ:=volume) 0 b)).symm

def difference (R₁ : ℝ → H →L[𝕜] H) (R₂ : ℝ → V →L[𝕜] V)
    (T : H →L[𝕜] V) (t : ℝ) : H →L[𝕜] V :=
  (R₂ t).comp T - T.comp (R₁ t)

omit [CompleteSpace H] [CompleteSpace V] in
theorem identity (r : 𝕜) (Q₁ R₁ : H →L[𝕜] H) (Q₂ R₂ : V →L[𝕜] V)
    (T K : H →L[𝕜] V)
    (hQ : Q₂.comp (K.comp Q₁) = R₂.comp (T.comp Q₁) - Q₂.comp (T.comp R₁))
    (hR : R₂.comp (K.comp R₁) =
      (1-r • Q₂).comp (T.comp R₁) - R₂.comp (T.comp (1-r • Q₁))) :
    R₂.comp T - T.comp R₁ = r • Q₂.comp (K.comp Q₁) - R₂.comp (K.comp R₁) := by
  rw [hQ,hR]
  ext x
  simp only [ContinuousLinearMap.comp_apply,sub_apply,
    smul_apply,smul_sub,map_sub,map_smul,one_apply_eq_self]
  abel

omit [CompleteSpace H] [CompleteSpace V] in
theorem difference_norm (Q₁ R₁ : ℝ → H →L[𝕜] H)
    (Q₂ R₂ : ℝ → V →L[𝕜] V) (T K : H →L[𝕜] V) (t : ℝ)
    (hQ₁ : ‖Q₁ t‖ ≤ (scale t)⁻¹) (hQ₂ : ‖Q₂ t‖ ≤ (scale t)⁻¹)
    (hR₁ : ‖R₁ t‖ ≤ (Real.sqrt (scale t))⁻¹)
    (hR₂ : ‖R₂ t‖ ≤ (Real.sqrt (scale t))⁻¹)
    (h : difference R₁ R₂ T t =
      ((scale t : ℝ) : 𝕜) • (Q₂ t).comp (K.comp (Q₁ t)) - (R₂ t).comp (K.comp (R₁ t))) :
    ‖difference R₁ R₂ T t‖ ≤ (2 * ‖K‖) * (scale t)⁻¹ := by
  have hr := scale_pos t
  have hroot := Real.sqrt_pos.mpr hr
  have hmulQ : ‖(Q₂ t).comp (K.comp (Q₁ t))‖ ≤ (scale t)⁻¹ * (‖K‖ * (scale t)⁻¹) :=
    ((Q₂ t).opNorm_comp_le _).trans
      (mul_le_mul hQ₂ ((K.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hQ₁ (norm_nonneg _)))
        (norm_nonneg _) (inv_nonneg.mpr hr.le))
  have hmulR : ‖(R₂ t).comp (K.comp (R₁ t))‖ ≤ (Real.sqrt (scale t))⁻¹ * (‖K‖ * (Real.sqrt (scale t))⁻¹) :=
    ((R₂ t).opNorm_comp_le _).trans
      (mul_le_mul hR₂ ((K.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hR₁ (norm_nonneg _)))
        (norm_nonneg _) (inv_nonneg.mpr hroot.le))
  rw [h]
  calc
    _ ≤ ‖((scale t : ℝ) : 𝕜) • (Q₂ t).comp (K.comp (Q₁ t))‖ + ‖(R₂ t).comp (K.comp (R₁ t))‖ :=
      norm_sub_le _ _
    _ ≤ scale t * ((scale t)⁻¹ * (‖K‖ * (scale t)⁻¹)) +
        (Real.sqrt (scale t))⁻¹ * (‖K‖ * (Real.sqrt (scale t))⁻¹) := by
      rw [norm_smul,RCLike.norm_ofReal,abs_of_nonneg hr.le]
      exact add_le_add (mul_le_mul_of_nonneg_left hmulQ hr.le) hmulR
    _ = _ := by
      field_simp [ne_of_gt hr,ne_of_gt hroot]
      rw [Real.sq_sqrt hr.le]
      ring

omit [CompleteSpace H] [CompleteSpace V] in
theorem difference_continuous (R₁ : ℝ → H →L[𝕜] H) (R₂ : ℝ → V →L[𝕜] V)
    (T : H →L[𝕜] V) (h₁ : Continuous R₁) (h₂ : Continuous R₂) :
    Continuous (difference R₁ R₂ T) :=
  (h₂.clm_comp continuous_const).sub (continuous_const.clm_comp h₁)

omit [CompleteSpace H] [CompleteSpace V] in
theorem difference_integrable (R₁ : ℝ → H →L[𝕜] H) (R₂ : ℝ → V →L[𝕜] V)
    (T : H →L[𝕜] V) (h₁ : Continuous R₁) (h₂ : Continuous R₂) (C : ℝ)
    (h : ∀ t, ‖difference R₁ R₂ T t‖ ≤ C * (scale t)⁻¹) :
    Integrable (difference R₁ R₂ T) := by
  exact (integrable_inv_one_add_sq.const_mul C).mono'
    (difference_continuous R₁ R₂ T h₁ h₂).aestronglyMeasurable
    (ae_of_all _ h)

theorem cutoff_difference (R₁ : ℝ → H →L[𝕜] H) (R₂ : ℝ → V →L[𝕜] V)
    (T : H →L[𝕜] V) (h₁ : Continuous R₁) (h₂ : Continuous R₂) (b : ℝ) :
    difference (fun b => cutoff R₁ b) (fun b => cutoff R₂ b) T b =
      cutoff (difference R₁ R₂ T) b := by
  let A : (V →L[𝕜] V) →L[𝕜] (H →L[𝕜] V) :=
    (ContinuousLinearMap.compL 𝕜 H V V).flip T
  let B : (H →L[𝕜] H) →L[𝕜] (H →L[𝕜] V) :=
    ContinuousLinearMap.compL 𝕜 H H V T
  have ha := h₂.intervalIntegrable (μ := volume) 0 b
  have hb := h₁.intervalIntegrable (μ := volume) 0 b
  change A (((2/Real.pi : ℝ) : 𝕜) • ∫ t in 0..b, R₂ t) -
    B (((2/Real.pi : ℝ) : 𝕜) • ∫ t in 0..b, R₁ t) =
      ((2/Real.pi : ℝ) : 𝕜) • ∫ t in 0..b, A (R₂ t) - B (R₁ t)
  rw [map_smul,map_smul,← smul_sub, ← A.intervalIntegral_comp_comm ha,
    ← B.intervalIntegral_comp_comm hb]
  congr 1
  symm
  exact intervalIntegral.integral_sub
    ((A.continuous.comp h₂).intervalIntegrable (μ := volume) 0 b)
    ((B.continuous.comp h₁).intervalIntegrable (μ := volume) 0 b)

theorem strong_difference (R₁ : ℝ → H →L[𝕜] H) (R₂ : ℝ → V →L[𝕜] V)
    (F₁ : H →L[𝕜] H) (F₂ : V →L[𝕜] V) (T : H →L[𝕜] V)
    (h₁ : Continuous R₁) (h₂ : Continuous R₂)
    (hF₁ : ∀ x, Tendsto (fun b : ℝ => cutoff R₁ b x) atTop (𝓝 (F₁ x)))
    (hF₂ : ∀ x, Tendsto (fun b : ℝ => cutoff R₂ b x) atTop (𝓝 (F₂ x)))
    (hI : Integrable (difference R₁ R₂ T)) :
    F₂.comp T - T.comp F₁ = ((2/Real.pi : ℝ) : 𝕜) • ∫ t in Ioi 0, difference R₁ R₂ T t := by
  have hlim : Tendsto (cutoff (difference R₁ R₂ T)) atTop
      (𝓝 (((2/Real.pi : ℝ) : 𝕜) • ∫ t in Ioi 0, difference R₁ R₂ T t)) :=
    tendsto_const_nhds.smul (intervalIntegral_tendsto_integral_Ioi 0 hI.integrableOn tendsto_id)
  ext x
  have hlim' := ((ContinuousLinearMap.apply 𝕜 V x).continuous.tendsto _).comp hlim
  have hlim'' : Tendsto (fun b : ℝ => cutoff (difference R₁ R₂ T) b x) atTop
      (𝓝 ((F₂.comp T - T.comp F₁) x)) := by
    simpa only [← cutoff_difference R₁ R₂ T h₁ h₂,difference,comp_apply,sub_apply,Function.comp_def] using
      ((hF₂ (T x)).sub ((T.continuous.tendsto _).comp (hF₁ x)))
  exact tendsto_nhds_unique hlim'' hlim'

omit [CompleteSpace H] in
theorem integral_compact (f : ℝ → H →L[𝕜] V) (hf : Integrable f)
    (hcont : Continuous f) (hc : ∀ t, IsCompactOperator (f t)) :
    IsCompactOperator (⇑((∫ t in Ioi 0, f t) : H →L[𝕜] V)) := by
  let C := compactOperator (RingHom.id 𝕜) H V
  have hC : IsClosed (C : Set (H →L[𝕜] V)) := isClosed_setOfPred_isCompactOperator
  let _ : CompleteSpace C := hC.completeSpace_coe
  let _ : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 C
  let F : ℝ → C := fun t => ⟨f t,hc t⟩
  have hF : Integrable F := hf.norm.mono' (hcont.subtype_mk _).aestronglyMeasurable
    (ae_of_all _ fun _ => le_rfl)
  let incl : C →L[𝕜] (H →L[𝕜] V) := C.subtypeL
  have he := ContinuousLinearMap.integral_comp_comm (𝕜 := 𝕜) (E := C) (Fₗ := H →L[𝕜] V) (μ := volume.restrict (Ioi 0)) incl hF.integrableOn
  rw [show (fun t => incl (F t)) = f from rfl] at he
  rw [he]
  exact (∫ t in Ioi 0, F t).property

theorem connection_compact (R₁ : ℝ → H →L[𝕜] H) (R₂ : ℝ → V →L[𝕜] V)
    (F₁ : H →L[𝕜] H) (F₂ : V →L[𝕜] V) (T : H →L[𝕜] V)
    (h₁ : Continuous R₁) (h₂ : Continuous R₂)
    (hF₁ : ∀ x, Tendsto (fun b : ℝ => cutoff R₁ b x) atTop (𝓝 (F₁ x)))
    (hF₂ : ∀ x, Tendsto (fun b : ℝ => cutoff R₂ b x) atTop (𝓝 (F₂ x)))
    (C : ℝ) (hbound : ∀ t, ‖difference R₁ R₂ T t‖ ≤ C * (scale t)⁻¹)
    (hc : ∀ t, IsCompactOperator (difference R₁ R₂ T t)) :
    IsCompactOperator (F₂.comp T - T.comp F₁) := by
  have hi := difference_integrable R₁ R₂ T h₁ h₂ C hbound
  rw [strong_difference R₁ R₂ F₁ F₂ T h₁ h₂ hF₁ hF₂ hi]
  exact (integral_compact _ hi (difference_continuous R₁ R₂ T h₁ h₂) hc).smul ((2/Real.pi : ℝ) : 𝕜)

end Bost.KK.BottResolvent
