module

public import Bost.Amenable.HigsonKasparovGaussianVectors

@[expose] public noncomputable section

open MeasureTheory Filter FourierTransform
open scoped InnerProductSpace FourierTransform SchwartzMap

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def gaussianSpectrumValue (c : ℝ) (p : E) : ℂ :=
  ((Real.pi : ℂ)/c)^((Module.finrank ℝ E : ℂ)/2)*
    (Real.exp (-(Real.pi^2/c*‖p‖^2)) : ℂ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussianSpectrumValue_ne_zero (c : ℝ) (hc : 0<c) (p : E) :
    gaussianSpectrumValue c p ≠ 0 := by
  apply mul_ne_zero
  · apply Complex.cpow_ne_zero_iff.mpr
    exact Or.inl (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      (Complex.ofReal_ne_zero.mpr hc.ne'))
  · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

theorem gaussianSpectrumValue_memLp (c : ℝ) (hc : 0<c) :
    MemLp (gaussianSpectrumValue (E:=E) c) 2 := by
  have h : 0 < Real.pi^2/c := div_pos (sq_pos_of_pos Real.pi_pos) hc
  exact ((memLp_gauss (V:=E) h).ofReal (K:=ℂ)).const_mul _

theorem fourier_gaussianValue (c : ℝ) (hc : 0<c) (p : E) :
    𝓕 (fun z : E => (Real.exp (-(c*‖z‖^2)) : ℂ)) p=gaussianSpectrumValue c p := by
  have hf : (fun z : E => (Real.exp (-(c*‖z‖^2)) : ℂ)) =
      fun z => Complex.exp (-(c:ℂ)*‖z‖^2) := by
    funext z
    simp only [Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_pow,neg_mul]
  rw [hf,fourier_gaussian_innerProductSpace (b:=(c:ℂ)) (by exact hc)]
  unfold gaussianSpectrumValue
  rw [Complex.ofReal_exp]
  congr 2
  push_cast
  ring

def gaussianSpectrumLp (c : ℝ) (hc : 0<c) : L2 E :=
  (gaussianSpectrumValue_memLp (E:=E) c hc).toLp _

theorem gaussianSpectrumLp_ae (c : ℝ) (hc : 0<c) :
    ⇑(gaussianSpectrumLp (E:=E) c hc) =ᵐ[volume] gaussianSpectrumValue c :=
  (gaussianSpectrumValue_memLp (E:=E) c hc).coeFn_toLp

theorem gaussianLp_fourier (c : ℝ) (hc : 0<c) :
    fourierEquiv (gaussianLp (E:=E) c hc)=gaussianSpectrumLp c hc := by
  let T := Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
  have hT : Function.Injective T := LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F:=ℂ) (μ:=(volume : Measure E)) (p:=2))
  apply hT
  change ((𝓕 (gaussianLp (E:=E) c hc) : L2 E) : 𝓢'(E,ℂ)) =
    ((gaussianSpectrumLp c hc : L2 E) : 𝓢'(E,ℂ))
  rw [← Lp.fourier_toTemperedDistribution_eq]
  ext ψ
  change Lp.toTemperedDistribution (gaussianLp c hc) (𝓕 ψ) =
    Lp.toTemperedDistribution (gaussianSpectrumLp c hc) ψ
  rw [Lp.toTemperedDistribution_apply,Lp.toTemperedDistribution_apply]
  let g (z : E) := (Real.exp (-(c*‖z‖^2)) : ℂ)
  have hg : Integrable g := Complex.ofRealCLM.integrable_comp (integrable_gauss (V:=E) hc)
  have hl : ∫ z, (𝓕 ψ : 𝓢(E,ℂ)) z • (gaussianLp c hc : L2 E) z =
      ∫ z, (𝓕 (ψ : E → ℂ)) z • g z := by
    apply integral_congr_ae
    filter_upwards [gaussianLp_ae (E:=E) c hc] with z hz
    rw [hz,show (𝓕 ψ : 𝓢(E,ℂ)) z=𝓕 (ψ : E → ℂ) z from congrFun (SchwartzMap.fourier_coe ψ) z]
  have hr : ∫ z, ψ z • (gaussianSpectrumLp c hc : L2 E) z =
      ∫ z, ψ z • 𝓕 g z := by
    apply integral_congr_ae
    filter_upwards [gaussianSpectrumLp_ae (E:=E) c hc] with z hz
    rw [hz,← fourier_gaussianValue c hc z]
  rw [hl,hr]
  have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ:=volume) (ν:=volume)
    (L:=innerₗ E) (f:=(ψ : E → ℂ)) (g:=g) Real.continuous_fourierChar
    (show Continuous fun p : E × E => ⟪p.1,p.2⟫_ℝ from continuous_fst.inner continuous_snd)
    ψ.integrable hg
  simpa only [Real.fourier_eq,VectorFourier.fourierIntegral,flip_innerₗ,innerₗ_apply_apply] using hh

end Bost.Amenable.HigsonKasparov
