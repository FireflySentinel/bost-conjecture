module

public import Bost.Amenable.Gaussian
public import Bost.Amenable.HigsonKasparovDeformationCovariance

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def gaussianLp (c : ℝ) (hc : 0<c) : L2 E :=
  (memLp_gauss (V:=E) hc).ofReal.toLp (fun z => (Real.exp (-(c*‖z‖^2)) : ℂ))

theorem gaussianLp_ae (c : ℝ) (hc : 0<c) :
    ⇑(gaussianLp (E:=E) c hc) =ᵐ[volume] fun z => (Real.exp (-(c*‖z‖^2)) : ℂ) :=
  ((memLp_gauss (V:=E) hc).ofReal (K:=ℂ)).coeFn_toLp

theorem gaussianLp_ne_zero (c : ℝ) (hc : 0<c) : gaussianLp (E:=E) c hc ≠ 0 := by
  intro h
  have he := (Lp.eq_zero_iff_ae_eq_zero.mp h)
  have hz := (gaussianLp_ae (E:=E) c hc).symm.trans he
  obtain ⟨z,hz⟩ := hz.exists
  exact Real.exp_ne_zero (-(c*‖z‖^2)) (Complex.ofReal_eq_zero.mp hz)

def translatedGaussian (c : ℝ) (hc : 0<c) (x : E) : L2 E :=
  shiftOp (-x) (gaussianLp c hc)

theorem translatedGaussian_ae (c : ℝ) (hc : 0<c) (x : E) :
    ⇑(translatedGaussian c hc x) =ᵐ[volume] fun z => (Real.exp (-(c*‖z-x‖^2)) : ℂ) := by
  have hz := (measurePreserving_add_right volume (-x)).quasiMeasurePreserving.ae
    (gaussianLp_ae (E:=E) c hc)
  filter_upwards [shiftOp_ae (-x) (gaussianLp c hc),hz] with z h₁ h₂
  rw [show translatedGaussian c hc x=shiftOp (-x) (gaussianLp c hc) from rfl,h₁]
  simpa only [sub_eq_add_neg] using h₂

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaussianNorm_split (x y z : E) :
    ‖z-x‖^2+‖z-y‖^2 = 2*‖z-(1/2:ℝ) • (x+y)‖^2+‖x-y‖^2/2 := by
  let p := z-(1/2:ℝ) • (x+y)
  let q := (1/2:ℝ) • (x-y)
  have h := parallelogram_law_with_norm ℝ p q
  have hp : p+q=z-y := by dsimp only [p,q]; module
  have hq : p-q=z-x := by dsimp only [p,q]; module
  have hn : ‖q‖^2=‖x-y‖^2/4 := by
    dsimp only [q]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (1/2:ℝ)),mul_pow]
    ring
  rw [hp,hq,hn] at h
  dsimp only [p] at h
  linarith

theorem translatedGaussian_inner (c : ℝ) (hc : 0<c) (x y : E) :
    ⟪translatedGaussian c hc x,translatedGaussian c hc y⟫_ℂ =
      (Real.exp (-(c*‖x-y‖^2/2)) : ℂ)*⟪gaussianLp (E:=E) c hc,gaussianLp c hc⟫_ℂ := by
  let p := (1/2:ℝ) • (x+y)
  let f (z : E) := ((Real.exp (-(2*c*‖z‖^2)) : ℝ) : ℂ)
  let k := ((Real.exp (-(c*‖x-y‖^2/2)) : ℝ) : ℂ)
  rw [L2.inner_def,L2.inner_def]
  have hg : ∫ z : E, ⟪gaussianLp c hc z,gaussianLp c hc z⟫_ℂ = ∫ z, f z := by
    apply integral_congr_ae
    filter_upwards [gaussianLp_ae (E:=E) c hc] with z hz
    rw [hz,RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul,← Real.exp_add]
    exact congrArg (fun a : ℝ => (Real.exp a : ℂ)) (by ring)
  rw [hg,← integral_const_mul]
  have hh : ∫ z, f (z-p) = ∫ z, f z := by
    let e := affineCoordinates (LinearIsometryEquiv.refl ℝ E) (-p)
    have hm : MeasurePreserving e volume volume :=
      affineCoordinates_measurePreserving (LinearIsometryEquiv.refl ℝ E) (-p)
    have h := hm.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding f
    change (∫ z : E, f (z + -p))=∫ z : E, f z at h
    simpa only [sub_eq_add_neg] using h
  have hk : ∫ z, k*f (z-p) = ∫ z, k*f z := by rw [integral_const_mul,integral_const_mul,hh]
  rw [← hk]
  apply integral_congr_ae
  filter_upwards [translatedGaussian_ae c hc x,translatedGaussian_ae c hc y] with z hx hy
  rw [hx,hy,RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul,← Real.exp_add]
  unfold k f
  rw [← Complex.ofReal_mul,← Real.exp_add]
  apply congrArg (fun a : ℝ => (Real.exp a : ℂ))
  rw [show -(c*‖z-y‖^2)+ -(c*‖z-x‖^2) = -c*(‖z-x‖^2+‖z-y‖^2) by ring,gaussianNorm_split]
  unfold p
  ring

def coherentGaussian (c : ℝ) (hc : 0<c) (x : E) : L2 E :=
  ((‖gaussianLp (E:=E) c hc‖ : ℝ):ℂ)⁻¹ • translatedGaussian c hc x

theorem coherentGaussian_inner (c : ℝ) (hc : 0<c) (x y : E) :
    ⟪coherentGaussian c hc x,coherentGaussian c hc y⟫_ℂ =
      (Real.exp (-(c*‖x-y‖^2/2)) : ℂ) := by
  unfold coherentGaussian
  rw [inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,translatedGaussian_inner,
    inner_self_eq_norm_sq_to_K]
  have hn : (‖gaussianLp (E:=E) c hc‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gaussianLp_ne_zero c hc))
  let r := (‖gaussianLp (E:=E) c hc‖ : ℂ)
  let a := (Real.exp (-(c*‖x-y‖^2/2)) : ℂ)
  change r⁻¹*(r⁻¹*(a*r^2))=a
  calc
    _ = a*(r*r⁻¹)^2 := by ring
    _ = a := by rw [mul_inv_cancel₀ hn,one_pow,mul_one]

end Bost.Amenable.HigsonKasparov
