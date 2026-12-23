module

public import Bost.Amenable.HigsonKasparovGaussianMehler
public import Bost.Amenable.HermiteBasis
public import Bost.Amenable.HigsonKasparovSpinor

@[expose] public noncomputable section

open MeasureTheory Set Polynomial ContinuousLinearMap Bost.Amenable
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Deformation

theorem gaussL_herm_translate (n : ℕ) (x : ℝ) :
    gaussL ((herm n).comp (X+C x))=(2*x)^n*Real.sqrt Real.pi := by
  induction n with
  | zero => rw [herm_zero,one_comp,gaussL_one,pow_zero,one_mul]
  | succ n ih =>
    let p := (herm n).comp (X+C x)
    have hd : (derivative (herm n)).comp (X+C x)=derivative p := by
      rw [show p=(herm n).comp (X+C x) from rfl,derivative_comp,derivative_add,derivative_X,
        derivative_C,add_zero,one_mul]
    have he : (herm (n+1)).comp (X+C x)=2*X*p+C (2*x)*p-derivative p := by
      simp only [herm_succ,Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.ofNat_comp,
        Polynomial.X_comp,hd,map_mul,C_ofNat,p]
      ring
    rw [he,gaussL_sub,gaussL_add,gaussL_C_mul,gaussL_derivative,pow_succ]
    change gaussL (2*X*p)+(2*x)*gaussL p-gaussL (2*X*p)=_
    rw [show gaussL p=(2*x)^n*Real.sqrt Real.pi from ih]
    ring

theorem integral_hermFun_translated_gaussian (n : ℕ) (x : ℝ) :
    (∫ t : ℝ, hermFun n t*Real.exp (-((t-x)^2/2))) =
      Real.exp (-(x^2/4))*(hermNorm n*x^n*Real.sqrt Real.pi) := by
  let f (t : ℝ) := ((herm n).comp (X+C (x/2))).eval t*Real.exp (-t^2)
  have h (t : ℝ) : hermFun n t*Real.exp (-((t-x)^2/2))=
      (Real.exp (-(x^2/4))*hermNorm n)*f (t + -(x/2)) := by
    unfold hermFun f
    rw [eval_comp,eval_add,eval_X,eval_C]
    have he : t+ -(x/2)+x/2=t := by ring
    rw [he]
    have hh : Real.exp (-(t^2/2))*Real.exp (-((t-x)^2/2)) =
        Real.exp (-(x^2/4))*Real.exp (-(t + -(x/2))^2) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    calc
      _ = hermNorm n * (herm n).eval t * (Real.exp (-(t^2/2))*Real.exp (-((t-x)^2/2))) := by ring
      _ = _ := by rw [hh]; ring
  simp_rw [h]
  rw [integral_const_mul,integral_add_right_eq_self]
  change (Real.exp (-(x^2/4))*hermNorm n)*gaussL ((herm n).comp (X+C (x/2)))=_
  rw [gaussL_herm_translate,show (2:ℝ)*(x/2)=x by ring]
  ring

def hermiteMoment {m : ℕ} (α : Fin m → ℕ) (x : RealVec m) : ℝ :=
  Real.exp (-(‖x‖^2/4))*∏ i, hermNorm (α i)*(x i)^(α i)*Real.sqrt Real.pi

theorem hermiteMoment_integral {m : ℕ} (α : Fin m → ℕ) (x : RealVec m) :
    (∫ z : RealVec m, hermD α z*Real.exp (-((1/2)*‖z-x‖^2))) = hermiteMoment α x := by
  have he (z : RealVec m) : hermD α z*Real.exp (-((1/2)*‖z-x‖^2)) =
      ∏ i, hermFun (α i) (z i)*Real.exp (-((z i-x i)^2/2)) := by
    rw [hermD,Finset.prod_mul_distrib,← Real.exp_sum,EuclideanSpace.real_norm_sq_eq]
    have ha : -((1/2:ℝ)*∑ i, (z i-x i)^2)=∑ i, -((z i-x i)^2/2) := by
      rw [Finset.sum_neg_distrib,← Finset.sum_div]
      ring
    simp only [PiLp.sub_apply,ha]
  simp_rw [he]
  rw [integral_euclidean_prod (fun i t => hermFun (α i) t*Real.exp (-((t-x i)^2/2)))]
  simp_rw [integral_hermFun_translated_gaussian]
  rw [Finset.prod_mul_distrib,← Real.exp_sum,hermiteMoment,EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_neg_distrib,Finset.sum_div]

theorem inner_hermDLp_translatedGaussian {m : ℕ} (α : Fin m → ℕ) (x : RealVec m) :
    ⟪hermDLp α,translatedGaussian (1/2) (by norm_num) x⟫_ℂ=(hermiteMoment α x : ℂ) := by
  rw [inner_hermDLp_left,← hermiteMoment_integral,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [translatedGaussian_ae (1/2) (by norm_num) x] with z hz
  rw [hz,Complex.ofReal_mul]

theorem hermiteMoment_scale {m : ℕ} (α : Fin m → ℕ) (r : ℝ) (x : RealVec m) :
    Real.exp (-((1-r^2)*‖x‖^2/4))*hermiteMoment α (r • x)=
      r^(∑ i, α i)*hermiteMoment α x := by
  unfold hermiteMoment
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have he : ∏ i : Fin m, hermNorm (α i)*((r • x) i)^(α i)*Real.sqrt Real.pi =
      r^(∑ i, α i)*∏ i, hermNorm (α i)*(x i)^(α i)*Real.sqrt Real.pi := by
    rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    change hermNorm (α i)*(r*x i)^(α i)*Real.sqrt Real.pi = _
    rw [mul_pow]
    ring
  rw [he]
  calc
    _ = r^(∑ i, α i) * (Real.exp (-((1-r^2)*‖x‖^2/4)) *
        Real.exp (-(r^2*‖x‖^2/4))) * ∏ i, hermNorm (α i)*(x i)^(α i)*Real.sqrt Real.pi := by ring
    _ = _ := by
      rw [← Real.exp_add,show -((1-r^2)*‖x‖^2/4)+ -(r^2*‖x‖^2/4)=-(‖x‖^2/4) by ring]
      ring

def gaussianHeatPhysical {m : ℕ} (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : L2 (RealVec m) →L[ℂ] L2 (RealVec m) :=
  let U := (finiteGaussianUnitary (E:=RealVec m) (1/2) (by norm_num)).toContinuousLinearEquiv
  U.toContinuousLinearMap.comp
    ((gaussianHeat (1/2) (by norm_num) r hr).comp U.symm.toContinuousLinearMap)

theorem gaussianHeatPhysical_coherent {m : ℕ} (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (x : RealVec m) :
    gaussianHeatPhysical r hr (coherentGaussian (1/2) (by norm_num) x) =
      gaussianHeatCoefficient (1/2) r x • coherentGaussian (1/2) (by norm_num) (r • x) := by
  let U := finiteGaussianUnitary (E:=RealVec m) (1/2) (by norm_num)
  have h (y : RealVec m) : U (gaussianKernelVector (1/2) (by norm_num) y)=
      coherentGaussian (1/2) (by norm_num) y := finiteGaussianUnitary_vector (1/2) (by norm_num) y
  change U (gaussianHeat (1/2) (by norm_num) r hr
    (U.symm (coherentGaussian (1/2) (by norm_num) x)))=_
  rw [← h x,U.symm_apply_apply,gaussianHeat_vector,map_smul,h]

theorem gaussianHeatPhysical_translate {m : ℕ} (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (x : RealVec m) :
    gaussianHeatPhysical r hr (translatedGaussian (1/2) (by norm_num) x) =
      gaussianHeatCoefficient (1/2) r x • translatedGaussian (1/2) (by norm_num) (r • x) := by
  have h := gaussianHeatPhysical_coherent r hr x
  let a := (‖gaussianLp (E:=RealVec m) (1/2) (by norm_num)‖ : ℂ)
  have ha : a≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gaussianLp_ne_zero _ _))
  change gaussianHeatPhysical r hr (a⁻¹ • translatedGaussian (1/2) (by norm_num) x)=
    gaussianHeatCoefficient (1/2) r x • (a⁻¹ • translatedGaussian (1/2) (by norm_num) (r • x)) at h
  rw [map_smul,smul_comm (gaussianHeatCoefficient (1/2) r x) a⁻¹] at h
  have hh := congrArg (fun z : L2 (RealVec m) => a • z) h
  simp only [smul_smul,← mul_assoc,mul_inv_cancel₀ ha,one_mul] at hh
  exact (one_smul ℂ _).symm.trans hh

theorem gaussianHeatPhysical_inner_coherent {m : ℕ} (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
    (α : Fin m → ℕ) (x : RealVec m) :
    ⟪hermDLp α,gaussianHeatPhysical r hr (coherentGaussian (1/2) (by norm_num) x)⟫_ℂ =
      (r:ℂ)^(∑ i, α i)*⟪hermDLp α,coherentGaussian (1/2) (by norm_num) x⟫_ℂ := by
  unfold coherentGaussian
  rw [map_smul,gaussianHeatPhysical_translate,inner_smul_right,inner_smul_right,inner_smul_right,
    inner_hermDLp_translatedGaussian,inner_hermDLp_translatedGaussian,gaussianHeatCoefficient]
  have he : (Real.exp (-((1-r^2)*‖x‖^2/4)) : ℂ)*(hermiteMoment α (r • x) : ℂ)=
      (r:ℂ)^(∑ i, α i)*(hermiteMoment α x : ℂ) := by
    rw [← Complex.ofReal_mul,hermiteMoment_scale,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [show -((1/2:ℝ)*(1-r^2)*‖x‖^2/2) = -((1-r^2)*‖x‖^2/4) by ring,he]
  ring

theorem gaussianHeatPhysical_inner {m : ℕ} (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
    (α : Fin m → ℕ) (u : L2 (RealVec m)) :
    ⟪hermDLp α,gaussianHeatPhysical r hr u⟫_ℂ = (r:ℂ)^(∑ i, α i)*⟪hermDLp α,u⟫_ℂ := by
  let U := finiteGaussianUnitary (E:=RealVec m) (1/2) (by norm_num)
  let T := U.toContinuousLinearEquiv.toContinuousLinearMap
  let f := (innerSL ℂ (hermDLp α)).comp ((gaussianHeatPhysical r hr).comp T)
  let g := (r:ℂ)^(∑ i, α i) • ((innerSL ℂ (hermDLp α)).comp T)
  have h : f=g := gaussianCLM_ext (1/2) (by norm_num) fun x => by
    change ⟪hermDLp α,gaussianHeatPhysical r hr (U (gaussianKernelVector (1/2) (by norm_num) x))⟫_ℂ =
      (r:ℂ)^(∑ i, α i)*⟪hermDLp α,U (gaussianKernelVector (1/2) (by norm_num) x)⟫_ℂ
    rw [show U (gaussianKernelVector (1/2) (by norm_num) x)=_ from finiteGaussianUnitary_vector _ _ x]
    exact gaussianHeatPhysical_inner_coherent r hr α x
  have he := DFunLike.congr_fun h (U.symm u)
  change ⟪hermDLp α,gaussianHeatPhysical r hr (U (U.symm u))⟫_ℂ =
    (r:ℂ)^(∑ i, α i)*⟪hermDLp α,U (U.symm u)⟫_ℂ at he
  rwa [U.apply_symm_apply] at he

theorem gaussianHeatPhysical_hermite {m : ℕ} (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
    (α : Fin m → ℕ) : gaussianHeatPhysical r hr (hermDLp α) = (r:ℂ)^(∑ i, α i) • hermDLp α := by
  apply (hermBasis m).repr.injective
  apply lp.ext
  funext β
  have ho := (orthonormal_iff_ite.mp (orthonormal_hermDLp (d:=m))) β α
  rw [(hermBasis m).repr_apply_apply,(hermBasis m).repr_apply_apply,coe_hermBasis,
    gaussianHeatPhysical_inner,inner_smul_right,ho]
  by_cases h : β=α
  · subst β
    rfl
  · simp [h]

end Bost.Amenable.HigsonKasparov
