module

public import Bost.Almost.DiracPhaseLocalized
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public noncomputable section

open Set MeasureTheory Filter LinearPMap ContinuousLinearMap
open scoped Topology InnerProductSpace Interval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)
    {Y Z : E →L[ℂ] E} (hY : ∀ x ∈ T.domain, Y x ∈ T.domain)
    (hZ : ∀ x ∈ T.domain, tot T (Y x) + Y (tot T x) = Z x)

include hY hZ in
theorem glam_anticommutator (s : ℝ) :
    glam hT s * Y + Y * glam hT s =
      ((1+s^2 : ℝ) : ℂ) • (rlam hT s * Z * rlam hT s) + glam hT s * Z * glam hT s := by
  ext x
  refine ext_inner_right ℂ fun y => ?_
  let c : ℂ := ((1+s^2 : ℝ) : ℂ)
  let u := rlam hT s x
  let v := rlam hT s y
  have hu := rlam_mem hT s x
  have hv := rlam_mem hT s y
  have hg1 := glam_mem hT s x
  have hg2 := glam_mem hT s y
  have ex : c • u + tot T (glam hT s x) = x := rlam_add_tot_glam hT s x
  have ey : c • v + tot T (glam hT s y) = y := rlam_add_tot_glam hT s y
  have hYg : Y (glam hT s x) ∈ T.domain := hY _ hg1
  have hZg : tot T (Y (glam hT s x)) + Y (tot T (glam hT s x)) = Z (glam hT s x) := hZ _ hg1
  have hZu : tot T (Y u) + Y (tot T u) = Z u := hZ _ hu
  have hYu : Y u ∈ T.domain := hY _ hu
  have tu : tot T u = glam hT s x := tot_rlam hT s x
  have tv : tot T v = glam hT s y := tot_rlam hT s y
  have hcc : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
  have L1 : ⟪(glam hT s * Y) x, y⟫_ℂ = c * ⟪Y u, glam hT s y⟫_ℂ -
      ⟪Y (glam hT s x), tot T (glam hT s y)⟫_ℂ + ⟪Z (glam hT s x), glam hT s y⟫_ℂ := by
    rw [mul_apply_eq_comp,sa_inner' (isSelfAdjoint_glam hT s)]
    conv_lhs => rw [← ex]
    rw [_root_.map_add,_root_.map_smul,inner_add_left,inner_smul_left,hcc]
    have e1 : Y (tot T (glam hT s x)) = Z (glam hT s x) - tot T (Y (glam hT s x)) := by
      rw [← hZg]
      abel
    rw [e1,inner_sub_left,sa_inner hT hYg hg2]
    ring
  have L2 : ⟪(Y * glam hT s) x, y⟫_ℂ = c * ⟪Y (glam hT s x), v⟫_ℂ +
      ⟪Y (glam hT s x), tot T (glam hT s y)⟫_ℂ := by
    rw [mul_apply_eq_comp]
    conv_lhs => rw [← ey]
    rw [inner_add_right,inner_smul_right]
  have L3 : ⟪Y u, glam hT s y⟫_ℂ = ⟪Z u, v⟫_ℂ - ⟪Y (glam hT s x), v⟫_ℂ := by
    rw [← tv,← sa_inner hT hYu hv]
    have e2 : tot T (Y u) = Z u - Y (tot T u) := by rw [← hZu]; abel
    rw [e2,tu,inner_sub_left]
  have R1 : ⟪(c • (rlam hT s * Z * rlam hT s) + glam hT s * Z * glam hT s) x, y⟫_ℂ =
      c * ⟪Z u,v⟫_ℂ + ⟪Z (glam hT s x),glam hT s y⟫_ℂ := by
    rw [_root_.add_apply,_root_.smul_apply,inner_add_left,inner_smul_left,hcc,
      mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,
      sa_inner' (isSelfAdjoint_rlam hT s),sa_inner' (isSelfAdjoint_glam hT s)]
  rw [_root_.add_apply,inner_add_left,L1,L2,L3,R1]
  ring

def antiResolventCorrection (K : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  ((1+t^2 : ℝ) : ℂ) • (rlam hT t*K*rlam hT t) + glam hT t*K*glam hT t

theorem antiResolventCorrection_norm_le (K : E →L[ℂ] E) (t : ℝ) :
    ‖antiResolventCorrection hT K t‖ ≤ 2 * ‖K‖ * (1+t^2)⁻¹ := by
  let c := 1+t^2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hR : ‖rlam hT t‖ ≤ c⁻¹ := by simpa only [one_div] using norm_rlam_le hT t
  have hG : ‖glam hT t‖ ≤ (Real.sqrt c)⁻¹ := by simpa only [one_div] using norm_glam_le hT t
  have h₁ : ‖rlam hT t * K * rlam hT t‖ ≤ c⁻¹ * ‖K‖ * c⁻¹ :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hR (norm_nonneg _))) hR (norm_nonneg _) (by positivity))
  have h₂ : ‖glam hT t * K * glam hT t‖ ≤ (Real.sqrt c)⁻¹ * ‖K‖ * (Real.sqrt c)⁻¹ :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hG (norm_nonneg _))) hG (norm_nonneg _) (by positivity))
  unfold antiResolventCorrection
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hc.le) h₂).trans_eq ?_
  have hc' : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  field_simp [hc.ne',hsc]
  rw [hc']
  dsimp only [c]
  ring

theorem continuous_antiResolventCorrection (K : E →L[ℂ] E) :
    Continuous (antiResolventCorrection hT K) := by
  unfold antiResolventCorrection
  have hR := continuous_rlam hT
  have hG := continuous_glam hT
  have hC : Continuous fun t : ℝ => ((1+t^2 : ℝ) : ℂ) := by fun_prop
  exact (hC.smul ((hR.mul continuous_const).mul hR)).add ((hG.mul continuous_const).mul hG)

theorem integrable_antiResolventCorrection (K : E →L[ℂ] E) :
    Integrable (antiResolventCorrection hT K) :=
  (integrable_inv_one_add_sq.const_mul (2*‖K‖)).mono'
    (continuous_antiResolventCorrection hT K).aestronglyMeasurable
    (.of_forall (antiResolventCorrection_norm_le hT K))

theorem antiResolventCorrection_compact (K : E →L[ℂ] E)
    (hK : IsCompactOperator (K * res hT)) (t : ℝ) :
    IsCompactOperator (antiResolventCorrection hT K t) := by
  unfold antiResolventCorrection
  rw [mul_assoc (rlam hT t),mul_assoc (glam hT t)]
  exact ((isCompactOperator_mul_left _ (compact_mul_rlam hT hK t)).smul _).add
    (isCompactOperator_mul_left _ (compact_mul_glam hT hK t))

theorem antiResolventCorrection_add (K L : E →L[ℂ] E) (t : ℝ) :
    antiResolventCorrection hT (K+L) t = antiResolventCorrection hT K t + antiResolventCorrection hT L t := by
  simp only [antiResolventCorrection,mul_add,add_mul,smul_add]
  abel

end Bost.Lafforgue.Dirac
