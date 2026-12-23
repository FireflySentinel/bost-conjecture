module

public import Bost.Amenable.HigsonKasparovGaussianField
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def linearGaussianC0 (L : E →L[ℝ] ℝ) (b : ℝ) (hb : 0<b) : C₀(E,ℂ) where
  toContinuousMap := ⟨fun x => ((L x*Real.exp (-(b*‖x‖^2))) : ℂ),by fun_prop⟩
  zero_at_infty' := by
    have hnorm : Tendsto (fun x : E => ‖x‖^2) (cocompact E) atTop := by
      simpa only [pow_two] using
        (tendsto_norm_cocompact_atTop (E:=E)).atTop_mul_atTop₀ tendsto_norm_cocompact_atTop
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) b hb).comp hnorm).const_mul ‖L‖
    have hh : Tendsto (fun x : E => ‖L‖*‖x‖*Real.exp (-(b*‖x‖^2))) (cocompact E) (𝓝 0) := by
      have he (x : E) : (‖x‖^2)^(1/2:ℝ)=‖x‖ := by
        rw [← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)]
      simpa only [Function.comp_apply,he,neg_mul,mul_assoc,mul_zero] using h
    apply squeeze_zero_norm (a:=fun x : E => ‖L‖*‖x‖*Real.exp (-(b*‖x‖^2))) _ hh
    intro x
    change ‖(L x : ℂ)*(Real.exp (-(b*‖x‖^2)) : ℂ)‖≤_
    rw [← Complex.ofReal_mul,Complex.norm_real,norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (L.le_opNorm x) (Real.exp_pos _).le

theorem linearGaussianC0_apply (L : E →L[ℝ] ℝ) (b : ℝ) (hb : 0<b) (x : E) :
    linearGaussianC0 L b hb x=(L x*Real.exp (-(b*‖x‖^2)) : ℝ) := (Complex.ofReal_mul _ _).symm

theorem scaleFunction_linearGaussianC0 (L : E →L[ℝ] ℝ) (b a : ℝ) (hb : 0<b) (ha : a≠0) :
    scaleFunction (linearGaussianC0 L b hb).toBCF a =
      (a:ℂ) • (linearGaussianC0 L (b*a^2) (mul_pos hb (sq_pos_of_ne_zero ha))).toBCF := by
  apply BoundedContinuousFunction.ext
  intro x
  rw [scaleFunction_apply]
  change linearGaussianC0 L b hb (a • x)=
    (a:ℂ)*linearGaussianC0 L (b*a^2) (mul_pos hb (sq_pos_of_ne_zero ha)) x
  rw [linearGaussianC0_apply,linearGaussianC0_apply,map_smul,smul_eq_mul,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs]
  have he : b*(a^2*‖x‖^2)=b*a^2*‖x‖^2 := by ring
  rw [he]
  push_cast
  ring

theorem linearGaussianC0_as_scale (L : E →L[ℝ] ℝ) (b : ℝ) (hb : 0<b) :
    (linearGaussianC0 L b hb).toBCF= (↑(Real.sqrt b) : ℂ)⁻¹ •
      scaleFunction (linearGaussianC0 L 1 zero_lt_one).toBCF (Real.sqrt b) := by
  rw [scaleFunction_linearGaussianC0 L 1 (Real.sqrt b) zero_lt_one (Real.sqrt_pos.mpr hb).ne',
    smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb).ne'),one_smul]
  congr 1
  simp only [one_mul,Real.sq_sqrt hb.le]

theorem tendsto_linearGaussianC0 {X : Type*} {l : Filter X} (L : E →L[ℝ] ℝ)
    {b : X → ℝ} (hb : ∀ x, 0<b x) {b₀ : ℝ} (hb₀ : 0<b₀) (h : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun x => (linearGaussianC0 L (b x) (hb x)).toBCF) l
      (𝓝 (linearGaussianC0 L b₀ hb₀).toBCF) := by
  refine Tendsto.congr (fun x => (linearGaussianC0_as_scale L (b x) (hb x)).symm) ?_
  rw [linearGaussianC0_as_scale L b₀ hb₀]
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hs
  have hcoeff := hc.inv₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb₀).ne')
  exact hcoeff.smul ((continuousAt_scaleFunction (linearGaussianC0 L 1 zero_lt_one) (Real.sqrt b₀)
    (Real.sqrt_pos.mpr hb₀).ne').tendsto.comp hs)

end Bost.Amenable.HigsonKasparov
