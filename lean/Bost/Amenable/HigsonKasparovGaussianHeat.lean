module

public import Bost.Amenable.HigsonKasparovGaussianTensor

@[expose] public noncomputable section

open Set Topology UniformSpace ContinuousLinearMap
open scoped InnerProductSpace TensorProduct

namespace Bost.Amenable.HigsonKasparov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (c : ℝ) (hc : 0<c)

theorem gaussianCLM_ext {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {f g : GaussianHilbert (H:=H) c hc →L[ℂ] Z}
    (h : ∀ x, f (gaussianKernelVector c hc x)=g (gaussianKernelVector c hc x)) : f=g := by
  apply ContinuousLinearMap.ext
  exact congrFun (Continuous.ext_on (gaussianKernelVector_span_dense c hc) f.continuous g.continuous
    (fun z hz => by
      induction hz using Submodule.span_induction with
      | mem y hy => obtain ⟨x,rfl⟩ := hy; exact h x
      | zero => rw [map_zero,map_zero]
      | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
      | smul r x _ hx => rw [map_smul,map_smul,hx]))

private theorem gaussianVector_ext {u v : GaussianHilbert (H:=H) c hc}
    (h : ∀ x, ⟪u,gaussianKernelVector c hc x⟫_ℂ=⟪v,gaussianKernelVector c hc x⟫_ℂ) : u=v := by
  have he : innerSL ℂ u=innerSL ℂ v := gaussianCLM_ext c hc h
  exact ext_inner_right ℂ fun z => DFunLike.congr_fun he z

def gaussianOrthogonalDilation (r : ℝ) (x : H) : WithLp 2 (H × H) :=
  WithLp.toLp 2 (r • x,Real.sqrt (1-r^2) • x)

theorem gaussianOrthogonalDilation_isometry (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    Isometry (gaussianOrthogonalDilation (H:=H) r) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖r • x-r • y‖^2+‖Real.sqrt (1-r^2) • x-Real.sqrt (1-r^2) • y‖^2=‖x-y‖^2
  have hr' : 0≤1-r^2 := sub_nonneg.mpr ((pow_le_pow_left₀ hr.1 hr.2 2).trans_eq (one_pow 2))
  rw [← smul_sub,← smul_sub,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs,Real.sq_sqrt hr']
  ring

def gaussianDilation (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    GaussianHilbert (H:=H) c hc →ₗᵢ[ℂ] GaussianTensor H H c hc :=
  (gaussianTensorUnitary c hc).toLinearIsometry.comp
    (gaussianIsometry c hc (gaussianOrthogonalDilation r) (gaussianOrthogonalDilation_isometry r hr))

def gaussianHeat (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    GaussianHilbert (H:=H) c hc →L[ℂ] GaussianHilbert (H:=H) c hc :=
  (gaussianTensorVacuum (E:=H) (V:=H) c hc).toContinuousLinearMap.adjoint.comp
    (gaussianDilation c hc r hr).toContinuousLinearMap

theorem norm_gaussianHeat_le (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ‖gaussianHeat (H:=H) c hc r hr‖≤1 := by
  have hv : ‖(gaussianTensorVacuum (E:=H) (V:=H) c hc).toContinuousLinearMap‖≤1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact ((gaussianTensorVacuum (E:=H) (V:=H) c hc).norm_map x).le
  have hd : ‖(gaussianDilation (H:=H) c hc r hr).toContinuousLinearMap‖≤1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact ((gaussianDilation c hc r hr).norm_map x).le
  unfold gaussianHeat
  exact (opNorm_comp_le _ _).trans (by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans hd)

def gaussianHeatCoefficient (r : ℝ) (x : H) : ℂ :=
  (Real.exp (-(c*(1-r^2)*‖x‖^2/2)) : ℂ)

theorem gaussianHeat_vector (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (x : H) :
    gaussianHeat c hc r hr (gaussianKernelVector c hc x)=
      gaussianHeatCoefficient c r x • gaussianKernelVector c hc (r • x) := by
  apply gaussianVector_ext c hc
  intro y
  let j := (gaussianTensorVacuum (E:=H) (V:=H) c hc).toContinuousLinearMap
  let d := (gaussianDilation (H:=H) c hc r hr).toContinuousLinearMap
  change ⟪j.adjoint (d (gaussianKernelVector c hc x)),gaussianKernelVector c hc y⟫_ℂ= _
  rw [adjoint_inner_left]
  have hd : d (gaussianKernelVector c hc x)=gaussianTensorVector c hc (gaussianOrthogonalDilation r x) := by
    change gaussianTensorUnitary c hc (gaussianIsometry c hc _ _ (gaussianKernelVector c hc x))=_
    rw [gaussianIsometry_vector,gaussianTensorUnitary_vector]
  rw [hd]
  change ⟪((gaussianKernelVector c hc (r • x) ⊗ₜ[ℂ]
      gaussianKernelVector c hc (Real.sqrt (1-r^2) • x) :
      GaussianHilbert (H:=H) c hc ⊗[ℂ] GaussianHilbert (H:=H) c hc) : GaussianTensor H H c hc),
    ((gaussianKernelVector c hc y ⊗ₜ[ℂ] gaussianKernelVector c hc (0:H) :
      GaussianHilbert (H:=H) c hc ⊗[ℂ] GaussianHilbert (H:=H) c hc) : GaussianTensor H H c hc)⟫_ℂ = _
  rw [Completion.inner_coe,TensorProduct.inner_tmul,inner_smul_left,gaussianHeatCoefficient,
    Complex.conj_ofReal]
  have he : ⟪gaussianKernelVector c hc (Real.sqrt (1-r^2) • x),gaussianKernelVector c hc (0:H)⟫_ℂ =
      (Real.exp (-(c*(1-r^2)*‖x‖^2/2)) : ℂ) := by
    rw [gaussianKernelVector_inner,sub_zero,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hr.1 hr.2 2))]
    exact congrArg (fun t : ℝ => (Real.exp t : ℂ)) (by ring)
  rw [he,mul_comm]

theorem gaussianHeat_mul (r s : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hrs : r*s ∈ Icc (0:ℝ) 1) :
    gaussianHeat (H:=H) c hc r hr*gaussianHeat c hc s hs=gaussianHeat c hc (r*s) hrs := by
  apply gaussianCLM_ext c hc
  intro x
  rw [mul_apply_eq_comp,gaussianHeat_vector c hc s hs x,map_smul,gaussianHeat_vector c hc r hr,
    gaussianHeat_vector c hc (r*s) hrs,smul_smul,smul_smul]
  have he : gaussianHeatCoefficient c s x*gaussianHeatCoefficient c r (s • x)=
      gaussianHeatCoefficient c (r*s) x := by
    unfold gaussianHeatCoefficient
    rw [← Complex.ofReal_mul,← Real.exp_add,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact congrArg (fun t : ℝ => (Real.exp t : ℂ)) (by ring)
  rw [he]

theorem gaussianHeat_one (h : (1:ℝ) ∈ Icc (0:ℝ) 1) : gaussianHeat (H:=H) c hc 1 h=1 := by
  apply gaussianCLM_ext c hc
  intro x
  rw [gaussianHeat_vector]
  simp [gaussianHeatCoefficient]

theorem gaussianHeat_zero (h : (0:ℝ) ∈ Icc (0:ℝ) 1) :
    gaussianHeat (H:=H) c hc 0 h=InnerProductSpace.rankOne ℂ (gaussianKernelVector c hc (0:H))
      (gaussianKernelVector c hc (0:H)) := by
  apply gaussianCLM_ext c hc
  intro x
  rw [gaussianHeat_vector,InnerProductSpace.rankOne_apply,gaussianKernelVector_inner]
  simp [gaussianHeatCoefficient]

end Bost.Amenable.HigsonKasparov
