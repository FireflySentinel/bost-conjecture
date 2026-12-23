module

public import Bost.Amenable.HigsonKasparovGaussianFourier

@[expose] public noncomputable section

open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def gaussianBounded (b : ℝ) (hb : 0≤b) : E →ᵇ ℂ :=
  boundedOf (fun z : E => (Real.exp (-(b*‖z‖^2)) : ℂ)) (by fun_prop) 1 (fun z => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb (sq_nonneg _))))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussianBounded_apply (b : ℝ) (hb : 0≤b) (z : E) :
    gaussianBounded b hb z=(Real.exp (-(b*‖z‖^2)) : ℂ) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaussianPosition_exponent (c b : ℝ) (h : c+b≠0) (x z : E) :
    b*‖z‖^2+c*‖z-x‖^2 = (b*c/(c+b))*‖x‖^2+(c+b)*‖z-(c/(c+b)) • x‖^2 := by
  rw [norm_sub_sq_real z x,norm_sub_sq_real z ((c/(c+b)) • x),real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  ring

theorem gaussianPosition_translate (c b : ℝ) (hc : 0<c) (hb : 0≤b) (x : E) :
    mulOp (gaussianBounded b hb) (translatedGaussian c hc x) =
      (Real.exp (-(b*c/(c+b)*‖x‖^2)) : ℂ) •
        translatedGaussian (c+b) (add_pos_of_pos_of_nonneg hc hb) ((c/(c+b)) • x) := by
  let y := (c/(c+b)) • x
  let h := add_pos_of_pos_of_nonneg hc hb
  let k := (Real.exp (-(b*c/(c+b)*‖x‖^2)) : ℂ)
  apply Lp.ext
  filter_upwards [mulOp_ae (gaussianBounded b hb) (translatedGaussian c hc x),
    translatedGaussian_ae c hc x,translatedGaussian_ae (c+b) h y,
    Lp.coeFn_smul k (translatedGaussian (c+b) h y)] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,gaussianBounded_apply]
  change _ = ((k • translatedGaussian (c+b) h y : L2 E) : E → ℂ) z
  rw [h₄,Pi.smul_apply,h₃,smul_eq_mul,← Complex.ofReal_mul,← Real.exp_add]
  unfold k
  rw [← Complex.ofReal_mul,← Real.exp_add]
  apply congrArg (fun t : ℝ => (Real.exp t : ℂ))
  dsimp only [y]
  linarith [gaussianPosition_exponent c b h.ne' x z]

def gaussianSpectralScale (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c d : ℝ) : ℂ := (↑(d/c) : ℂ)^((Module.finrank ℝ E : ℂ)/2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaussianSpectrumValue_mul (c d : ℝ) (hc : 0<c) (hd : 0<d) (b : ℝ)
    (h : Real.pi^2/c+b=Real.pi^2/d) (z : E) :
    (Real.exp (-(b*‖z‖^2)) : ℂ)*gaussianSpectrumValue c z =
      gaussianSpectralScale E c d*gaussianSpectrumValue d z := by
  unfold gaussianSpectrumValue gaussianSpectralScale
  have hbase : ((d : ℂ)/c)*((Real.pi : ℂ)/d)=(Real.pi : ℂ)/c := by
    field_simp [Complex.ofReal_ne_zero.mpr hc.ne',Complex.ofReal_ne_zero.mpr hd.ne']
  have hpower := (Complex.mul_cpow_ofReal_nonneg (div_nonneg hd.le hc.le)
    (div_nonneg Real.pi_pos.le hd.le) ((Module.finrank ℝ E:ℂ)/2)).symm
  simp only [Complex.ofReal_div,hbase] at hpower
  rw [Complex.ofReal_div]
  let n := (Module.finrank ℝ E:ℂ)/2
  have he : (Real.exp (-(b*‖z‖^2)) : ℂ)*(Real.exp (-(Real.pi^2/c*‖z‖^2)):ℂ)=
      (Real.exp (-(Real.pi^2/d*‖z‖^2)):ℂ) := by
    rw [← Complex.ofReal_mul,← Real.exp_add]
    apply congrArg (fun t : ℝ => (Real.exp t : ℂ))
    linarith [congrArg (fun t : ℝ => t*‖z‖^2) h]
  calc
    _ = ((Real.pi:ℂ)/c)^n*((Real.exp (-(b*‖z‖^2)) : ℂ)*(Real.exp (-(Real.pi^2/c*‖z‖^2)):ℂ)) := by ring
    _ = ((Real.pi:ℂ)/c)^n*(Real.exp (-(Real.pi^2/d*‖z‖^2)):ℂ) := by rw [he]
    _ = _ := by
      rw [show ((Real.pi:ℂ)/c)^n=((d:ℂ)/c)^n*((Real.pi:ℂ)/d)^n from hpower.symm,mul_assoc]

theorem gaussianMomentum_vacuum (c d : ℝ) (hc : 0<c) (hd : 0<d) (b : ℝ) (hb : 0≤b)
    (h : Real.pi^2/c+b=Real.pi^2/d) :
    multiplier (gaussianBounded b hb) (gaussianLp (E:=E) c hc)=
      gaussianSpectralScale E c d • gaussianLp d hd := by
  apply fourierEquiv.injective
  rw [multiplier,transfer_repr,map_smul,gaussianLp_fourier,gaussianLp_fourier]
  apply Lp.ext
  filter_upwards [mulOp_ae (gaussianBounded b hb) (gaussianSpectrumLp (E:=E) c hc),
    gaussianSpectrumLp_ae (E:=E) c hc,gaussianSpectrumLp_ae (E:=E) d hd,
    Lp.coeFn_smul (gaussianSpectralScale E c d) (gaussianSpectrumLp (E:=E) d hd)] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₄,Pi.smul_apply,h₃,gaussianBounded_apply,smul_eq_mul]
  exact gaussianSpectrumValue_mul c d hc hd b h z

theorem gaussianMomentum_translate (c d : ℝ) (hc : 0<c) (hd : 0<d) (b : ℝ) (hb : 0≤b)
    (h : Real.pi^2/c+b=Real.pi^2/d) (x : E) :
    multiplier (gaussianBounded b hb) (translatedGaussian c hc x)=
      gaussianSpectralScale E c d • translatedGaussian d hd x := by
  have hcomm : multiplier (gaussianBounded (E:=E) b hb)*shiftOp (-x) =
      shiftOp (-x)*multiplier (gaussianBounded b hb) := by
    rw [← multiplier_shiftSymbol,← multiplier_mul,← multiplier_mul,mul_comm]
  unfold translatedGaussian
  change (multiplier (gaussianBounded b hb)*shiftOp (-x) : L2 E →L[ℂ] L2 E) (gaussianLp c hc)=_
  rw [hcomm,mul_apply_eq_comp,gaussianMomentum_vacuum c d hc hd b hb h,map_smul]

end Bost.Amenable.HigsonKasparov
