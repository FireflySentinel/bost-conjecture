module

public import Bost.Almost.DiracCutoff

@[expose] public section

noncomputable section
open Set Filter MeasureTheory LinearPMap ContinuousLinearMap
open scoped Topology Interval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

theorem continuous_cfc_cutoffDensity : Continuous (fun t => cfc (cutoffDensity t) (sres hT)) := by
  let R := sres hT
  have hR : IsSelfAdjoint R := isSelfAdjoint_sres hT
  have hC := ContinuousMap.continuous_mkD_restrict_of_uncurry cutoffDensity
    (0 : C(spectrum ℝ R, ℝ)) continuous_cutoffDensity.continuousOn
  rw [show (fun t => cfc (cutoffDensity t) R) = fun t =>
    cfcL (a := R) hR (ContinuousMap.mkD ((spectrum ℝ R).domRestrict (cutoffDensity t)) 0)
    from funext fun _ => cfc_eq_cfcL_mkD _ R hR]
  exact (cfcL (a := R) hR).continuous.comp hC

theorem continuous_glam : Continuous (glam hT) := by
  rw [show glam hT = (fun t => btr hT * cfc (cutoffDensity t) (sres hT)) from funext (glam_eq_cfc hT)]
  exact continuous_const.mul (continuous_cfc_cutoffDensity hT)

theorem continuous_winv : Continuous (winv hT) := by
  let g (t r : ℝ) := (1 + t ^ 2 * max r 0)⁻¹
  let R := res hT
  have hR : IsSelfAdjoint R := isSelfAdjoint_res hT
  have hg : Continuous (Function.uncurry g) := by
    unfold g Function.uncurry
    exact (by fun_prop : Continuous (fun x : ℝ × ℝ => 1+x.1^2 * max x.2 0)).inv₀ fun _ => by positivity
  have hC := ContinuousMap.continuous_mkD_restrict_of_uncurry g
    (0 : C(spectrum ℝ R, ℝ)) hg.continuousOn
  show Continuous (fun t => cfc (g t) R)
  simp_rw [cfc_eq_cfcL_mkD _ R hR]
  exact (cfcL (a := R) hR).continuous.comp hC

theorem continuous_rlam : Continuous (rlam hT) := continuous_const.mul (continuous_winv hT)

theorem cutoffTransform_integral {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in 0..b, glam hT t) = cutoffTransform hT b := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  let A := E →L[ℂ] E
  let R := sres hT
  let B : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A (btr hT)
  have hR : IsSelfAdjoint R := isSelfAdjoint_sres hT
  have hC := (continuous_cfc_cutoffDensity hT).intervalIntegrable (μ := volume) 0 b
  have hi : (∫ t in Ioc 0 b, cfc (cutoffDensity t) R) = cfc (fun r : ℝ => Real.arctan (b*r)) R := by
    apply Eq.symm
    have hB (t : ℝ) (r : ℝ) (hr : r ∈ spectrum ℝ R) : ‖cutoffDensity t r‖ ≤ ‖R‖ := by
      have hd : 1 ≤ 1 + (t*r)^2 := le_add_of_nonneg_right (sq_nonneg (t*r))
      rw [cutoffDensity, ← div_eq_mul_inv, norm_div, Real.norm_of_nonneg (zero_le_one.trans hd)]
      exact (div_le_self (norm_nonneg _) hd).trans (spectrum.norm_le_norm_of_mem hr)
    have hK : IntegrableOn (fun _ : ℝ => ‖R‖) (Ioc 0 b) :=
      integrableOn_const ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
    have he := cfc_setIntegral (μ := (volume : Measure ℝ)) measurableSet_Ioc cutoffDensity (fun _ => ‖R‖)
      R continuous_cutoffDensity.continuousOn (.of_forall hB) hK.2 hR
    rw [← he]
    exact cfc_congr fun r _ => (cutoffDensity_integral r b).symm.trans (intervalIntegral.integral_of_le hb)
  calc
    _ = ∫ t in 0..b, B (cfc (cutoffDensity t) R) := intervalIntegral.integral_congr fun t _ => glam_eq_cfc hT t
    _ = B (∫ t in 0..b, cfc (cutoffDensity t) R) := B.intervalIntegral_comp_comm hC
    _ = _ := by rw [intervalIntegral.integral_of_le hb, hi]; rfl

theorem cutoffTransform_strong (x : E) :
    Tendsto (fun b => cutoffTransform hT b x) atTop (𝓝 ((Real.pi/2) • btr hT x)) := by
  let L : E →L[ℂ] E := (Real.pi/2) • btr hT
  let A (b : ℝ) : E →L[ℂ] E := cutoffTransform hT b-L
  have hL : ‖L‖ ≤ Real.pi/2 := by
    rw [show L = (Real.pi/2) • btr hT from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_btr_le hT, mul_nonneg (show 0 ≤ Real.pi/2 by positivity) (sub_nonneg.2 (norm_btr_le hT))]
  have hA (b : ℝ) (hb : 0 ≤ b) : ‖A b‖ ≤ Real.pi := by
    exact (norm_sub_le _ _).trans (by linarith [cutoffTransform_norm_le hT hb])
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := ε/(2*Real.pi)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨y,hy⟩ := (Metric.mem_closure_range_iff).mp (denseRange_sres hT x) δ hδ
  rw [dist_eq_norm] at hy
  have hz : Tendsto (fun b : ℝ => b⁻¹ * ‖y‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const ‖y‖
  filter_upwards [eventually_gt_atTop (0 : ℝ), hz.eventually_lt_const (half_pos hε)] with b hb hby
  change dist (cutoffTransform hT b x) (L x) < ε
  rw [dist_eq_norm]
  change ‖A b x‖ < ε
  have he : A b x = A b (x-sres hT y)+A b (sres hT y) := by
    rw [← (A b).map_add, sub_add_cancel]
  have hx : ‖A b (x-sres hT y)‖ < ε/2 := by
    calc
      _ ≤ ‖A b‖ * ‖x-sres hT y‖ := (A b).le_opNorm _
      _ ≤ Real.pi * ‖x-sres hT y‖ := mul_le_mul_of_nonneg_right (hA b hb.le) (norm_nonneg _)
      _ < Real.pi * δ := mul_lt_mul_of_pos_left hy Real.pi_pos
      _ = ε/2 := by dsimp only [δ]; field_simp
  have hy' : ‖A b (sres hT y)‖ < ε/2 :=
    ((A b * sres hT).le_opNorm y).trans_lt <|
      (mul_le_mul_of_nonneg_right (cutoffTransform_error hT hb) (norm_nonneg _)).trans_lt hby
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith)

end Bost.Lafforgue.Dirac
