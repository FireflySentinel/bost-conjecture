module

public import Bost.Amenable.HigsonKasparovGaussianHeat
public import Bost.Amenable.HigsonKasparovGaussianSandwich
public import Bost.Amenable.HigsonKasparovGaussianDensity

@[expose] public noncomputable section

open Set ContinuousLinearMap MeasureTheory

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def mehlerPositionWidth (c r : ℝ) : ℝ := c*(1-r)/(1+r)

def mehlerMomentumWidth (c r : ℝ) : ℝ := Real.pi^2*(1-r^2)/(2*c*r)

theorem mehlerPositionWidth_pos (c r : ℝ) (hc : 0<c) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < mehlerPositionWidth c r :=
  div_pos (mul_pos hc (sub_pos.mpr hr.2)) (add_pos_of_pos_of_nonneg zero_lt_one hr.1.le)

theorem mehlerMomentumWidth_pos (c r : ℝ) (hc : 0<c) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < mehlerMomentumWidth c r := by
  have hs : r^2<1 := (pow_lt_pow_left₀ hr.2 hr.1.le (by decide : (2:ℕ)≠0)).trans_eq (one_pow 2)
  exact div_pos (mul_pos (sq_pos_of_pos Real.pi_pos) (sub_pos.mpr hs)) (mul_pos (mul_pos two_pos hc) hr.1)

def mehlerSandwich (c r : ℝ) (hc : 0<c) (hr : r ∈ Ioo (0:ℝ) 1) : L2 E →L[ℂ] L2 E :=
  let M := mulOp (gaussianBounded (mehlerPositionWidth c r) (mehlerPositionWidth_pos c r hc hr).le)
  M*multiplier (gaussianBounded (mehlerMomentumWidth c r) (mehlerMomentumWidth_pos c r hc hr).le)*M

theorem mehlerSandwich_translate (c r : ℝ) (hc : 0<c) (hr : r ∈ Ioo (0:ℝ) 1) (x : E) :
    mehlerSandwich c r hc hr (translatedGaussian c hc x) =
      gaussianSpectralScale E 1 r • (gaussianHeatCoefficient c r x • translatedGaussian c hc (r • x)) := by
  let b := mehlerPositionWidth c r
  let a := mehlerMomentumWidth c r
  let d := 2*c*r/(1+r)
  have hr₁ : 0<r := hr.1
  have hr₂ : r<1 := hr.2
  have hp : 0<1+r := by positivity
  have hb : 0≤b := (mehlerPositionWidth_pos c r hc hr).le
  have ha : 0≤a := (mehlerMomentumWidth_pos c r hc hr).le
  have hd : 0<d := by unfold d; positivity
  have hcb : 0<c+b := add_pos_of_pos_of_nonneg hc hb
  have hdb : 0<d+b := add_pos_of_pos_of_nonneg hd hb
  have hsum : d+b=c := by
    dsimp only [d,b,mehlerPositionWidth]
    field_simp
    ring
  have hsum' : c+b=2*c/(1+r) := by
    dsimp only [b,mehlerPositionWidth]
    field_simp
    ring
  have hdratio : d/(c+b)=r := by
    rw [hsum']
    dsimp only [d]
    field_simp
  have hfreq : Real.pi^2/(c+b)+a=Real.pi^2/d := by
    rw [hsum']
    dsimp only [a,d,mehlerMomentumWidth]
    field_simp
    ring
  let y := (c/(c+b)) • x
  have hy : (d/(d+b)) • y=r • x := by
    dsimp only [y]
    rw [smul_smul,hsum,hsum']
    congr 1
    dsimp only [d]
    field_simp
  have hscalar : (Real.exp (-(b*c/(c+b)*‖x‖^2)) : ℂ)*
      (Real.exp (-(b*d/(d+b)*‖y‖^2)) : ℂ)=gaussianHeatCoefficient c r x := by
    unfold gaussianHeatCoefficient
    rw [← Complex.ofReal_mul,← Real.exp_add]
    apply congrArg (fun t : ℝ => (Real.exp t : ℂ))
    dsimp only [y]
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hsum,hsum']
    dsimp only [b,d,mehlerPositionWidth]
    field_simp
    ring
  unfold mehlerSandwich
  change ((mulOp (gaussianBounded b hb)*multiplier (gaussianBounded a ha)*
    mulOp (gaussianBounded b hb) : L2 E →L[ℂ] L2 E)) (translatedGaussian c hc x)=_
  rw [mul_apply_eq_comp,mul_apply_eq_comp,gaussianPosition_translate c b hc hb,map_smul,
    gaussianMomentum_translate (c+b) d hcb hd a ha hfreq,map_smul,map_smul,gaussianPosition_translate d b hd hb]
  change (Real.exp (-(b*c/(c+b)*‖x‖^2)) : ℂ) • (gaussianSpectralScale E (c+b) d •
    ((Real.exp (-(b*d/(d+b)*‖y‖^2)) : ℂ) • translatedGaussian (d+b) hdb ((d/(d+b)) • y))) = _
  have hshift : translatedGaussian (d+b) hdb ((d/(d+b)) • y)=translatedGaussian c hc (r • x) := by
    rw [hy]
    revert hdb
    rw [hsum]
    intro h
    rfl
  have hscale : gaussianSpectralScale E (c+b) d=gaussianSpectralScale E 1 r := by
    simp only [gaussianSpectralScale,hdratio,div_one]
  rw [hshift,hscale,← hscalar,mul_smul]
  exact smul_comm _ _ _

theorem mehlerSandwich_intertwines (c r : ℝ) (hc : 0<c) (hr : r ∈ Ioo (0:ℝ) 1) :
    (mehlerSandwich c r hc hr).comp (finiteGaussianUnitary (E:=E) c hc).toContinuousLinearEquiv.toContinuousLinearMap =
      gaussianSpectralScale E 1 r • ((finiteGaussianUnitary c hc).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (gaussianHeat c hc r (show r ∈ Icc (0:ℝ) 1 from Ioo_subset_Icc_self hr))) := by
  apply gaussianCLM_ext c hc
  intro x
  change mehlerSandwich c r hc hr (finiteGaussianUnitary c hc (gaussianKernelVector c hc x)) =
    gaussianSpectralScale E 1 r • finiteGaussianUnitary c hc
      (gaussianHeat c hc r (show r ∈ Icc (0:ℝ) 1 from Ioo_subset_Icc_self hr) (gaussianKernelVector c hc x))
  rw [finiteGaussianUnitary_vector,gaussianHeat_vector,map_smul,finiteGaussianUnitary_vector]
  unfold coherentGaussian
  rw [map_smul,mehlerSandwich_translate]
  simp only [smul_smul]
  congr 1
  ring

end Bost.Amenable.HigsonKasparov
