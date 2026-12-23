module

public import Bost.Lafforgue.Dirac.Resolvent
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section
open Set Filter MeasureTheory LinearPMap ContinuousLinearMap
open scoped Topology Interval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

def cutoffDensity (t r : ℝ) : ℝ := r * (1 + (t * r) ^ 2)⁻¹

theorem continuous_cutoffDensity : Continuous (Function.uncurry cutoffDensity) := by
  unfold Function.uncurry cutoffDensity
  apply continuous_snd.mul
  exact (by fun_prop : Continuous (fun x : ℝ × ℝ => 1 + (x.1 * x.2) ^ 2)).inv₀ fun _ => by positivity

theorem cutoffDensity_integral (r b : ℝ) :
    (∫ t in 0..b, cutoffDensity t r) = Real.arctan (b * r) := by
  calc
    _ = r • (∫ t in 0..b, (1 + (t * r) ^ 2)⁻¹) := intervalIntegral.integral_const_mul r _
    _ = ∫ t in 0..(b*r), (1 + t ^ 2)⁻¹ := by
      simpa only [zero_mul] using intervalIntegral.smul_integral_comp_mul_right
        (a := 0) (b := b) (fun t : ℝ => (1 + t ^ 2)⁻¹) r
    _ = _ := by rw [integral_inv_one_add_sq, Real.arctan_zero, sub_zero]

theorem glam_eq_cfc (t : ℝ) :
    glam hT t = btr hT * cfc (cutoffDensity t) (sres hT) := by
  let g (r : ℝ) := (1 + t ^ 2 * max r 0)⁻¹
  let q (r : ℝ) := r ^ 2
  let R := sres hT
  have hR : IsSelfAdjoint R := isSelfAdjoint_sres hT
  have hg : Continuous g := (by fun_prop : Continuous fun r : ℝ => 1 + t ^ 2 * max r 0).inv₀ fun _ => by positivity
  have hq : Continuous q := continuous_id.pow 2
  have hqR : cfc q R = res hT := by
    rw [cfc_pow_id R 2 hR, pow_two]
    exact sres_mul_sres hT
  have hW : winv hT t = cfc (g ∘ q) R := by
    rw [cfc_comp g q R hR (hg.continuousOn) hq.continuousOn, hqR]
    rfl
  have hD : cfc (cutoffDensity t) R = R * winv hT t := by
    calc
      _ = cfc (fun r : ℝ => r * (g ∘ q) r) R := by
        apply cfc_congr
        intro r _
        change r * (1 + (t * r) ^ 2)⁻¹ = r * (1 + t ^ 2 * max (r ^ 2) 0)⁻¹
        rw [max_eq_left (sq_nonneg r), mul_pow]
      _ = cfc (fun r : ℝ => r) R * cfc (g ∘ q) R :=
        cfc_mul (fun r : ℝ => r) (g ∘ q) R continuous_id.continuousOn (hg.comp hq).continuousOn
      _ = _ := by rw [cfc_id' ℝ R hR, hW]
  have hB : btr hT * R = resT hT := ContinuousLinearMap.ext (btr_sres hT)
  rw [hD, ← mul_assoc, hB, glam]

def cutoffTransform (b : ℝ) : E →L[ℂ] E :=
  btr hT * cfc (fun r : ℝ => Real.arctan (b*r)) (sres hT)

theorem cutoffTransform_norm_le {b : ℝ} (hb : 0 ≤ b) : ‖cutoffTransform hT b‖ ≤ Real.pi / 2 := by
  have hC : ‖cfc (fun r : ℝ => Real.arctan (b*r)) (sres hT)‖ ≤ Real.pi/2 := by
    refine norm_cfc_le (by positivity) fun r hr => ?_
    have hr₀ := spectrum_nonneg_of_nonneg (CFC.sqrt_nonneg (res hT)) hr
    rw [Real.norm_of_nonneg (Real.arctan_nonneg.2 (mul_nonneg hb hr₀))]
    exact (Real.arctan_lt_pi_div_two _).le
  exact (norm_mul_le _ _).trans ((mul_le_mul (norm_btr_le hT) hC (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem cutoffTransform_error {b : ℝ} (hb : 0 < b) :
    ‖(cutoffTransform hT b-(Real.pi/2) • btr hT) * sres hT‖ ≤ b⁻¹ := by
  let R := sres hT
  let a (r : ℝ) := Real.arctan (b*r)
  let c : ℝ := Real.pi/2
  have hR : IsSelfAdjoint R := isSelfAdjoint_sres hT
  have ha : Continuous a := Real.continuous_arctan.comp (continuous_const.mul continuous_id)
  have hspec : ‖cfc (fun r : ℝ => (a r - c)*r) R‖ ≤ b⁻¹ := by
    refine norm_cfc_le (inv_nonneg.2 hb.le) fun r hr => ?_
    have hr₀ := spectrum_nonneg_of_nonneg (CFC.sqrt_nonneg (res hT)) hr
    by_cases hz : r = 0
    · simp [hz, hb.le]
    have hrp : 0 < r := lt_of_le_of_ne hr₀ (Ne.symm hz)
    have hbr : 0 < b*r := mul_pos hb hrp
    have hlt : a r < c := Real.arctan_lt_pi_div_two _
    rw [norm_mul, Real.norm_of_nonneg hr₀, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hlt.le), neg_sub]
    change (Real.pi/2-Real.arctan (b*r))*r ≤ b⁻¹
    rw [← Real.arctan_inv_of_pos hbr]
    refine (mul_le_mul_of_nonneg_right (Real.arctan_le_self (inv_pos.2 hbr).le) hr₀).trans_eq ?_
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  have hc : cfc (fun r : ℝ => (a r-c)*r) R = (cfc a R-c • (1 : E →L[ℂ] E))*R := by
    rw [cfc_mul (fun r => a r-c) (fun r => r) R (ha.sub continuous_const).continuousOn continuous_id.continuousOn,
      cfc_sub a (fun _ => c) R ha.continuousOn continuous_const.continuousOn, cfc_id' ℝ R hR,
      cfc_const c R hR, Algebra.algebraMap_eq_smul_one]
  change ‖(btr hT * cfc a R-c • btr hT)*R‖ ≤ _
  have he : (btr hT * cfc a R-c • btr hT)*R = btr hT * ((cfc a R-c • (1 : E →L[ℂ] E))*R) := by
    rw [← mul_assoc, mul_sub, mul_smul_comm, mul_one]
  rw [he, ← hc]
  exact (norm_mul_le _ _).trans ((mul_le_mul (norm_btr_le hT) hspec (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

end Bost.Lafforgue.Dirac
