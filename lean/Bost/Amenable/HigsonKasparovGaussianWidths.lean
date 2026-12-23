module

public import Bost.Amenable.HigsonKasparovGaussianMehler
public import Bost.Amenable.HigsonKasparovDeformationSection
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public noncomputable section

open Filter Set Topology
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def gaussianC0 (b : ℝ) (hb : 0<b) : C₀(E,ℂ) where
  toContinuousMap := ⟨fun z : E => (Real.exp (-(b*‖z‖^2)) : ℂ),by fun_prop⟩
  zero_at_infty' := by
    have h₁ : Tendsto (fun z : E => ‖z‖^2) (cocompact E) atTop := by
      simpa only [pow_two] using
        (tendsto_norm_cocompact_atTop (E:=E)).atTop_mul_atTop₀ tendsto_norm_cocompact_atTop
    have h₂ := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hb).mpr h₁))
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp h₂

theorem gaussianC0_toBCF (b : ℝ) (hb : 0<b) : (gaussianC0 (E:=E) b hb).toBCF=gaussianBounded b hb.le :=
  BoundedContinuousFunction.ext fun _ => rfl

theorem scaleFunction_gaussianC0 (b a : ℝ) (hb : 0<b) :
    scaleFunction (gaussianC0 (E:=E) b hb).toBCF a=gaussianBounded (b*a^2) (by positivity) := by
  apply BoundedContinuousFunction.ext
  intro z
  rw [scaleFunction_apply,gaussianC0_toBCF,gaussianBounded_apply,gaussianBounded_apply,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact congrArg (fun t : ℝ => (Real.exp t : ℂ)) (by ring)

def heatWidth (t : ℝ) : ℝ := (2*t)⁻¹

def heatDecay (t : ℝ) : ℝ := Real.exp (-2*t)

theorem heatWidth_pos (t : Time) : 0 < heatWidth t := by
  have ht := t.property.1
  exact inv_pos.mpr (by positivity)

theorem heatDecay_mem (t : Time) : heatDecay t ∈ Ioo (0:ℝ) 1 := by
  refine ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr ?_⟩
  have ht := t.property.1
  linarith

theorem heatDecay_tendsto : Tendsto (fun t : Time => heatDecay t) zeroFilter (𝓝 1) := by
  unfold heatDecay
  simpa only [mul_zero,Real.exp_zero] using (time_tendsto_zero.const_mul (-2)).rexp

theorem mehlerPositionWidth_tendsto :
    Tendsto (fun t : Time => mehlerPositionWidth (heatWidth t) (heatDecay t)) zeroFilter (𝓝 (1/2)) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-2*t)) (-2) 0 := by
    simpa only [id_eq,mul_zero,Real.exp_zero,one_mul,mul_one] using
      (((hasDerivAt_id (0:ℝ)).const_mul (-2)).exp)
  have hn := hd.tendsto_slope_zero.neg.comp time_tendsto_zero_punctured
  have hs : Tendsto (fun t : Time => (1-heatDecay t)/(t:ℝ)) zeroFilter (𝓝 2) := by
    convert hn using 1
    · funext t
      simp only [Function.comp_apply,zero_add,mul_zero,Real.exp_zero,smul_eq_mul,heatDecay,div_eq_mul_inv]
      ring_nf
    · norm_num
  have h := hs.div ((heatDecay_tendsto.const_add 1).const_mul 2) (by norm_num)
  convert h using 1
  · funext t
    change mehlerPositionWidth (heatWidth t) (heatDecay t) =
      ((1-heatDecay t)/(t:ℝ))/(2*(1+heatDecay t))
    unfold mehlerPositionWidth heatWidth
    have ha : 0 < 1+heatDecay t := add_pos zero_lt_one (heatDecay_mem t).1
    field_simp [time_ne_zero t,ha.ne']
  · norm_num

theorem mehlerMomentumWidth_div_sq_tendsto :
    Tendsto (fun t : Time => mehlerMomentumWidth (heatWidth t) (heatDecay t)/(t:ℝ)^2)
      zeroFilter (𝓝 (4*Real.pi^2)) := by
  have h₁ : HasDerivAt (fun t : ℝ => Real.exp (2*t)) 2 0 := by
    simpa only [id_eq,mul_zero,Real.exp_zero,one_mul,mul_one] using
      (((hasDerivAt_id (0:ℝ)).const_mul 2).exp)
  have h₂ : HasDerivAt (fun t : ℝ => Real.exp (-2*t)) (-2) 0 := by
    simpa only [id_eq,mul_zero,Real.exp_zero,one_mul,mul_one] using
      (((hasDerivAt_id (0:ℝ)).const_mul (-2)).exp)
  have hd := (h₁.sub h₂).tendsto_slope_zero.comp time_tendsto_zero_punctured
  have he : Tendsto (fun t : Time => (Real.exp (2*(t:ℝ))-heatDecay t)/(t:ℝ)) zeroFilter (𝓝 4) := by
    convert hd using 1
    · funext t
      simp only [Function.comp_apply,Pi.sub_apply,zero_add,mul_zero,Real.exp_zero,sub_self,sub_zero,
        smul_eq_mul,heatDecay,div_eq_mul_inv]
      ring_nf
    · norm_num
  convert he.const_mul (Real.pi^2) using 1
  · funext t
    have hor : heatDecay t ≠ 0 := (Real.exp_pos _).ne'
    have hei : Real.exp (2*(t:ℝ))=(heatDecay t)⁻¹ := by
      rw [heatDecay,← Real.exp_neg]
      congr 1
      ring
    change mehlerMomentumWidth (heatWidth t) (heatDecay t)/(t:ℝ)^2 =
      Real.pi^2*((Real.exp (2*(t:ℝ))-heatDecay t)/(t:ℝ))
    rw [hei]
    unfold mehlerMomentumWidth heatWidth
    field_simp [time_ne_zero t,hor]
  · ring_nf

end Bost.Amenable.HigsonKasparov
