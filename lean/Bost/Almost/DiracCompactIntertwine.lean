module

public import Bost.Almost.DiracCutoffLimit
public import Bost.Almost.DiracLocalizedCompact
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

@[expose] public section

noncomputable section
open Set MeasureTheory Filter LinearPMap ContinuousLinearMap
open scoped Topology InnerProductSpace Interval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

theorem compact_mul_sres {Z : E →L[ℂ] E} (hZ : IsCompactOperator (Z * res hT)) :
    IsCompactOperator (Z * sres hT) := by
  apply isCompactOperator_of_mul_adjoint
  rw [star_mul, (isSelfAdjoint_sres hT).star_eq, mul_assoc, ← mul_assoc (sres hT), sres_mul_sres, ← mul_assoc]
  exact isCompactOperator_mul_right hZ (star Z)

theorem compact_mul_glam {Z : E →L[ℂ] E} (hZ : IsCompactOperator (Z * res hT)) (t : ℝ) :
    IsCompactOperator (Z * glam hT t) := by
  have hB : sres hT * btr hT = resT hT :=
    (commute_btr_sres hT).eq.symm.trans (ContinuousLinearMap.ext (btr_sres hT))
  rw [glam, ← hB, ← mul_assoc, ← mul_assoc]
  exact isCompactOperator_mul_right (isCompactOperator_mul_right (compact_mul_sres hT hZ) (btr hT)) (winv hT t)

theorem compact_mul_rlam {Z : E →L[ℂ] E} (hZ : IsCompactOperator (Z * res hT)) (t : ℝ) :
    IsCompactOperator (Z * rlam hT t) := by
  rw [rlam, ← mul_assoc]
  exact isCompactOperator_mul_right hZ (winv hT t)

private theorem compact_integral {f : ℝ → E →L[ℂ] E} {μ : Measure ℝ} (hf : Integrable f μ)
    (hc : ∀ x, IsCompactOperator (f x)) : IsCompactOperator (↑(∫ x, f x ∂μ) : E → E) := by
  let K := compactOperator (RingHom.id ℂ) E E
  let : IsClosed (K : Set (E →L[ℂ] E)) := isClosed_setOfPred_isCompactOperator
  change (∫ x, f x ∂μ) ∈ K
  apply (Submodule.Quotient.mk_eq_zero K).mp
  change K.mkQL (∫ x, f x ∂μ) = 0
  rw [← K.mkQL.integral_comp_comm hf]
  have hz (x : ℝ) : K.mkQL (f x) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr (hc x)
  simp only [hz, integral_zero]

variable {T₁ T₂ : E →ₗ.[ℂ] E} (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂) {Y Z : E →L[ℂ] E}
  (hY : ∀ x ∈ T₁.domain, Y x ∈ T₂.domain)
  (hZ : ∀ x ∈ T₁.domain, tot T₂ (Y x) - Y (tot T₁ x) = Z x)

include hY hZ in
theorem glam_intertwine_norm (t : ℝ) : ‖glam h₂ t * Y - Y * glam h₁ t‖ ≤ 2 * ‖Z‖ * (1+t^2)⁻¹ := by
  let c := 1+t^2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hR₁ : ‖rlam h₁ t‖ ≤ c⁻¹ := by simpa only [one_div] using norm_rlam_le h₁ t
  have hR₂ : ‖rlam h₂ t‖ ≤ c⁻¹ := by simpa only [one_div] using norm_rlam_le h₂ t
  have hG₁ : ‖glam h₁ t‖ ≤ (Real.sqrt c)⁻¹ := by simpa only [one_div] using norm_glam_le h₁ t
  have hG₂ : ‖glam h₂ t‖ ≤ (Real.sqrt c)⁻¹ := by simpa only [one_div] using norm_glam_le h₂ t
  have h₁' : ‖rlam h₂ t * Z * rlam h₁ t‖ ≤ c⁻¹ * ‖Z‖ * c⁻¹ :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hR₂ (norm_nonneg _))) hR₁ (norm_nonneg _) (by positivity))
  have h₂' : ‖glam h₂ t * Z * glam h₁ t‖ ≤ (Real.sqrt c)⁻¹ * ‖Z‖ * (Real.sqrt c)⁻¹ :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hG₂ (norm_nonneg _))) hG₁ (norm_nonneg _) (by positivity))
  rw [glam_intertwine h₁ h₂ hY hZ, ← show c = 1+t^2 from rfl]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁' hc.le) h₂').trans_eq ?_
  have hc' : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  field_simp [hc.ne', hsc]
  rw [hc']
  dsimp only [c]
  ring

include hY hZ in
theorem integrable_glam_intertwine :
    Integrable (fun t => glam h₂ t * Y - Y * glam h₁ t) := by
  have hC : Continuous (fun t => glam h₂ t * Y - Y * glam h₁ t) :=
    ((continuous_glam h₂).mul continuous_const).sub (continuous_const.mul (continuous_glam h₁))
  exact (integrable_inv_one_add_sq.const_mul (2 * ‖Z‖)).mono'
    hC.aestronglyMeasurable (.of_forall (glam_intertwine_norm h₁ h₂ hY hZ))

include hY hZ in
theorem btr_intertwine_integral :
    (∫ t in Ioi (0 : ℝ), (glam h₂ t * Y - Y * glam h₁ t)) =
      (Real.pi/2) • (btr h₂ * Y - Y * btr h₁) := by
  let A := E →L[ℂ] E
  let F (t : ℝ) := glam h₂ t * Y - Y * glam h₁ t
  have hInt : Integrable F := integrable_glam_intertwine h₁ h₂ hY hZ
  let L : A := ∫ t in Ioi (0 : ℝ), F t
  have hL : Tendsto (fun b : ℝ => ∫ t in 0..b, F t) atTop (𝓝 L) :=
    intervalIntegral_tendsto_integral_Ioi 0 hInt.integrableOn tendsto_id
  let Rm : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip Y
  let Lm : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A Y
  have hI {b : ℝ} (hb : 0 ≤ b) : (∫ t in 0..b, F t) = cutoffTransform h₂ b * Y - Y * cutoffTransform h₁ b := by
    have hR := (continuous_glam h₂).intervalIntegrable (μ := volume) 0 b
    have hL' := (continuous_glam h₁).intervalIntegrable (μ := volume) 0 b
    calc
      _ = (∫ t in 0..b, Rm (glam h₂ t)) - (∫ t in 0..b, Lm (glam h₁ t)) :=
        intervalIntegral.integral_sub ((Rm.continuous.comp (continuous_glam h₂)).intervalIntegrable 0 b)
          ((Lm.continuous.comp (continuous_glam h₁)).intervalIntegrable 0 b)
      _ = _ := by rw [Rm.intervalIntegral_comp_comm hR, Lm.intervalIntegral_comp_comm hL',
          cutoffTransform_integral h₂ hb, cutoffTransform_integral h₁ hb]; rfl
  have hEq (x : E) : L x = (Real.pi/2) • (btr h₂ * Y - Y * btr h₁) x := by
    have hx := ((ContinuousLinearMap.apply ℂ E x).continuous.tendsto L).comp hL
    have hy := (cutoffTransform_strong h₂ (Y x)).sub
      ((Y.continuous.tendsto _).comp (cutoffTransform_strong h₁ x))
    have hx' : Tendsto (fun b => cutoffTransform h₂ b (Y x)-Y (cutoffTransform h₁ b x)) atTop (𝓝 (L x)) := by
      refine hx.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
      exact congrArg (fun U : A => U x) (hI hb)
    refine (tendsto_nhds_unique hx' hy).trans ?_
    change (Real.pi/2) • btr h₂ (Y x) - Y ((Real.pi/2) • btr h₁ x) =
      (Real.pi/2) • (btr h₂ (Y x) - Y (btr h₁ x))
    rw [Y.map_smul_of_tower, smul_sub]
  exact ContinuousLinearMap.ext hEq

include hY hZ in
theorem btr_intertwine_compact (hK : IsCompactOperator (Z * res h₁)) :
    IsCompactOperator (btr h₂ * Y - Y * btr h₁) := by
  let A := E →L[ℂ] E
  let F (t : ℝ) := glam h₂ t * Y - Y * glam h₁ t
  have hFC (t : ℝ) : IsCompactOperator (F t) := by
    rw [show F t = glam h₂ t * Y - Y * glam h₁ t from rfl, glam_intertwine h₁ h₂ hY hZ]
    rw [mul_assoc (rlam h₂ t), mul_assoc (glam h₂ t)]
    exact ((isCompactOperator_mul_left _ (compact_mul_rlam h₁ hK t)).smul _).sub
      (isCompactOperator_mul_left _ (compact_mul_glam h₁ hK t))
  have hInt : Integrable F := integrable_glam_intertwine h₁ h₂ hY hZ
  let L : A := ∫ t in Ioi (0 : ℝ), F t
  have hLC : IsCompactOperator L := compact_integral hInt.integrableOn hFC
  have he : L = (Real.pi/2) • (btr h₂ * Y - Y * btr h₁) := btr_intertwine_integral h₁ h₂ hY hZ
  have hc : Real.pi/2 ≠ 0 := by positivity
  have h := hLC.smul (Real.pi/2)⁻¹
  rw [he] at h
  change IsCompactOperator (↑((Real.pi/2)⁻¹ • ((Real.pi/2) • (btr h₂ * Y - Y * btr h₁))) : E → E) at h
  rwa [inv_smul_smul₀ hc] at h

include hY hZ in
theorem btr_intertwine_norm_le : ‖btr h₂ * Y - Y * btr h₁‖ ≤ 2 * ‖Z‖ := by
  have hπ : 0 < Real.pi/2 := by positivity
  have hi : ‖∫ t in Ioi (0 : ℝ), (glam h₂ t * Y-Y*glam h₁ t)‖ ≤
      ∫ t in Ioi (0 : ℝ), (2*‖Z‖)*(1+t^2)⁻¹ :=
    norm_integral_le_of_norm_le ((integrable_inv_one_add_sq.const_mul (2*‖Z‖)).integrableOn)
      (.of_forall (glam_intertwine_norm h₁ h₂ hY hZ))
  rw [btr_intertwine_integral h₁ h₂ hY hZ,norm_smul,Real.norm_of_nonneg hπ.le,
    integral_const_mul,integral_Ioi_inv_one_add_sq, Real.arctan_zero,sub_zero,mul_comm (2*‖Z‖)] at hi
  exact le_of_mul_le_mul_left hi hπ

end Bost.Lafforgue.Dirac
