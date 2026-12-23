module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
open MeasureTheory Real Complex FourierTransform Filter
open scoped RealInnerProductSpace Nat FourierTransform ContDiff

namespace Bost.Amenable

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem integrable_gauss {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : V => Real.exp (-(c * ‖x‖ ^ 2))) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (c : ℂ)) (by simpa using hc) 0 0
  refine h.norm.congr (ae_of_all _ fun x => ?_)
  simp only [Complex.norm_exp, zero_mul, add_zero]
  congr 1
  simp [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul]

theorem memLp_gauss {c : ℝ} (hc : 0 < c) :
    MemLp (fun x : V => Real.exp (-(c * ‖x‖ ^ 2))) 2 := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
  refine (integrable_gauss (V := V) (by linarith : 0 < 2 * c)).congr (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
  ring_nf

theorem integrable_exp_mul_gauss_mul {f : V → ℂ} (hf : MemLp f 2) (c : ℝ) :
    Integrable (fun x => Real.exp (c * ‖x‖) * ‖(Real.exp (-(‖x‖ ^ 2 / 2)) : ℂ) * f x‖) := by
  have h4 : Integrable (fun x : V => Real.exp (-((1 / 4) * ‖x‖ ^ 2)) * ‖f x‖) :=
    (memLp_gauss (V := V) (by norm_num : (0 : ℝ) < 1 / 4)).integrable_mul hf.norm
  refine (h4.const_mul (Real.exp (c ^ 2))).mono' (by
    refine (Continuous.aestronglyMeasurable (by fun_prop)).mul ?_
    exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable).norm)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hx : c * ‖x‖ + -(‖x‖ ^ 2 / 2) ≤ c ^ 2 + -((1 / 4) * ‖x‖ ^ 2) := by
    nlinarith [sq_nonneg (c - ‖x‖ / 2)]
  have he := Real.exp_le_exp.2 hx
  rw [Real.exp_add, Real.exp_add] at he
  calc Real.exp (c * ‖x‖) * (Real.exp (-(‖x‖ ^ 2 / 2)) * ‖f x‖)
      = (Real.exp (c * ‖x‖) * Real.exp (-(‖x‖ ^ 2 / 2))) * ‖f x‖ := by ring
    _ ≤ (Real.exp (c ^ 2) * Real.exp (-((1 / 4) * ‖x‖ ^ 2))) * ‖f x‖ :=
        mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ = Real.exp (c ^ 2) * (Real.exp (-((1 / 4) * ‖x‖ ^ 2)) * ‖f x‖) := by ring

theorem fourier_gauss_mul_eq_zero {f : V → ℂ} (hf : MemLp f 2)
    (h : ∀ (ξ : V) (n : ℕ), ∫ x, ((⟪x, ξ⟫ ^ n * Real.exp (-(‖x‖ ^ 2 / 2)) : ℝ) : ℂ) * f x = 0)
    (ξ : V) : 𝓕 (fun x => (Real.exp (-(‖x‖ ^ 2 / 2)) : ℂ) * f x) ξ = 0 := by
  set g : V → ℂ := fun x => (Real.exp (-(‖x‖ ^ 2 / 2)) : ℂ) * f x with hg
  have hgm : AEStronglyMeasurable g :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable
  let z : V → ℂ := fun x => ((-2 * π * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I
  have hz : ∀ x, ‖z x‖ ≤ 2 * π * ‖ξ‖ * ‖x‖ := fun x => by
    simp only [z, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_neg, abs_two, abs_of_pos Real.pi_pos]
    have := abs_real_inner_le_norm x ξ
    nlinarith [Real.pi_pos, norm_nonneg x, norm_nonneg ξ, abs_nonneg ⟪x, ξ⟫]
  have hsum := hasSum_integral_of_dominated_convergence
    (F := fun (n : ℕ) x => (z x ^ n / (n ! : ℂ)) * g x) (f := fun x => Complex.exp (z x) * g x)
    (fun n x => (2 * π * ‖ξ‖ * ‖x‖) ^ n / (n ! : ℝ) * ‖g x‖)
    (fun n => ((show Continuous fun x => z x ^ n / (n ! : ℂ) by
      simp only [z]; fun_prop).aestronglyMeasurable).mul hgm)
    (fun n => ae_of_all _ fun x => by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      gcongr
      exact hz x)
    (ae_of_all _ fun x => ((Real.summable_pow_div_factorial _).mul_right _))
    (by
      refine (integrable_exp_mul_gauss_mul hf (2 * π * ‖ξ‖)).congr (ae_of_all _ fun x => ?_)
      simp only
      rw [tsum_mul_right, (NormedSpace.expSeries_div_hasSum_exp (2 * π * ‖ξ‖ * ‖x‖)).tsum_eq,
        ← Real.exp_eq_exp_ℝ])
    (ae_of_all _ fun x => by
      have := (NormedSpace.expSeries_div_hasSum_exp (z x)).mul_right (g x)
      rwa [← Complex.exp_eq_exp_ℂ] at this)
  have hzero : ∀ n : ℕ, ∫ x, (z x ^ n / (n ! : ℂ)) * g x = 0 := fun n => by
    have hpt : ∀ x, (z x ^ n / (n ! : ℂ)) * g x = ((-2 * π * Complex.I) ^ n / (n ! : ℂ)) *
        (((⟪x, ξ⟫ ^ n * Real.exp (-(‖x‖ ^ 2 / 2)) : ℝ) : ℂ) * f x) := fun x => by
      simp only [z, g]
      push_cast
      ring
    simp_rw [hpt]
    rw [integral_const_mul, h ξ n, mul_zero]
  simp only [hzero] at hsum
  have h0 := hsum.unique hasSum_zero
  rw [fourier_eq']
  simp only [smul_eq_mul]
  exact h0

theorem ae_eq_zero_of_orthogonal_gauss {f : V → ℂ} (hf : MemLp f 2)
    (h : ∀ (ξ : V) (n : ℕ), ∫ x, ((⟪x, ξ⟫ ^ n * Real.exp (-(‖x‖ ^ 2 / 2)) : ℝ) : ℂ) * f x = 0) :
    f =ᵐ[volume] 0 := by
  set g : V → ℂ := fun x => (Real.exp (-(‖x‖ ^ 2 / 2)) : ℂ) * f x with hg
  have hgi : Integrable g := by
    have h0 := integrable_exp_mul_gauss_mul hf 0
    simp only [zero_mul, Real.exp_zero, one_mul] at h0
    exact h0.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
      (ae_of_all _ fun x => le_rfl)
  have hF : ∀ ξ, 𝓕 g ξ = 0 := fourier_gauss_mul_eq_zero hf h
  have hg0 : ∀ᵐ x, g x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hgi.locallyIntegrable fun u hu hus => ?_
    let uc : V → ℂ := fun x => (u x : ℂ)
    have huc : ContDiff ℝ ∞ uc := Complex.ofRealCLM.contDiff.comp hu
    have hucs : HasCompactSupport uc := hus.comp_left Complex.ofReal_zero
    let S : SchwartzMap V ℂ := hucs.toSchwartzMap huc
    let ψ : SchwartzMap V ℂ := 𝓕⁻ S
    have hψ : ∀ x, 𝓕 (ψ : V → ℂ) x = uc x := fun x => by
      rw [← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
      rfl
    have hsa := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := innerₗ V) (f := (ψ : V → ℂ)) (g := g) Real.continuous_fourierChar
      (show Continuous fun p : V × V => ⟪p.1, p.2⟫ from continuous_fst.inner continuous_snd)
      (ψ.integrable) hgi
    have hflip : ∀ x, VectorFourier.fourierIntegral 𝐞 volume (innerₗ V).flip g x = 𝓕 g x :=
      fun x => by
        rw [flip_innerₗ]
        rfl
    simp only [hflip, hF, smul_zero, integral_zero] at hsa
    have hL : ∫ ξ, VectorFourier.fourierIntegral 𝐞 volume (innerₗ V) (ψ : V → ℂ) ξ • g ξ =
        ∫ x, u x • g x := by
      congr 1
      funext ξ
      rw [show VectorFourier.fourierIntegral 𝐞 volume (innerₗ V) (ψ : V → ℂ) ξ =
        𝓕 (ψ : V → ℂ) ξ from rfl, hψ]
      simp [uc, Complex.real_smul]
    rw [← hL, hsa]
  filter_upwards [hg0] with x hx
  simp only [g, mul_eq_zero, Complex.ofReal_eq_zero] at hx
  rcases hx with hx | hx
  · exact absurd hx (Real.exp_pos _).ne'
  · simpa using hx

end Bost.Amenable
