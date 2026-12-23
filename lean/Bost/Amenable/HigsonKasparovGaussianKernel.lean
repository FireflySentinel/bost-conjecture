module

public import Bost.Amenable.HigsonKasparovGaussianVectors
public import Mathlib.Analysis.InnerProductSpace.Reproducing

@[expose] public noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def gaussianKernel (c : ℝ) : Matrix H H (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun x y => (Real.exp (-(c*‖x-y‖^2/2)) : ℂ) • (1 : ℂ →L[ℂ] ℂ)

omit [InnerProductSpace ℝ H] in
theorem gaussianKernel_isHermitian (c : ℝ) : (gaussianKernel (H:=H) c).IsHermitian := by
  apply Matrix.ext
  intro x y
  change star ((Real.exp (-(c*‖y-x‖^2/2)) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) =
    (Real.exp (-(c*‖x-y‖^2/2)) : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  rw [star_smul,star_one,norm_sub_rev]
  have h : star ((Real.exp (-(c*‖x-y‖^2/2))) : ℂ) = (Real.exp (-(c*‖x-y‖^2/2)) : ℂ) :=
    Complex.conj_ofReal _
  rw [h]

theorem gaussianKernel_posSemidef (c : ℝ) (hc : 0<c) : (gaussianKernel (H:=H) c).PosSemidef := by
  classical
  apply RKHS.posSemidef_iff_re_sum_kernel'.mpr
  refine ⟨gaussianKernel_isHermitian c,fun v => ?_⟩
  let V := Submodule.span ℝ (v.support : Set H)
  let : FiniteDimensional ℝ V := FiniteDimensional.span_finset ℝ v.support
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let u (x : H) : Deformation.L2 V :=
    if hx : x ∈ v.support then coherentGaussian c hc ⟨x,Submodule.subset_span hx⟩ else 0
  have hxy (x y : H) (hx : x ∈ v.support) (hy : y ∈ v.support) :
      ⟪gaussianKernel c y x (v x),v y⟫_ℂ=⟪v x • u x,v y • u y⟫_ℂ := by
    have hu : ⟪u x,u y⟫_ℂ=(Real.exp (-(c*‖x-y‖^2/2)) : ℂ) := by
      change ⟪(if hx' : x ∈ v.support then
        coherentGaussian c hc (⟨x,Submodule.subset_span hx'⟩ : V) else 0),
        (if hy' : y ∈ v.support then
        coherentGaussian c hc (⟨y,Submodule.subset_span hy'⟩ : V) else 0)⟫_ℂ=_
      rw [dite_eq_left hx,dite_eq_left hy]
      exact coherentGaussian_inner c hc _ _
    rw [inner_smul_left,inner_smul_right,hu]
    change ⟪(Real.exp (-(c*‖y-x‖^2/2)) : ℂ) • v x,v y⟫_ℂ = _
    rw [inner_smul_left,RCLike.inner_apply,Complex.conj_ofReal,norm_sub_rev]
    ring
  let z := ∑ x ∈ v.support, v x • u x
  have he : v.sum (fun x a => v.sum (fun y b => ⟪gaussianKernel c y x a,b⟫_ℂ))=⟪z,z⟫_ℂ := by
    unfold z Finsupp.sum
    rw [sum_inner]
    simp_rw [inner_sum]
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hxy x y hx hy
  rw [he,inner_self_eq_norm_sq]
  positivity

abbrev GaussianHilbert (c : ℝ) (hc : 0<c) :=
  letI : Fact ((gaussianKernel (H:=H) c).PosSemidef) := ⟨gaussianKernel_posSemidef c hc⟩
  RKHS.OfKernel (gaussianKernel (H:=H) c)

def gaussianKernelVector (c : ℝ) (hc : 0<c) (x : H) : GaussianHilbert (H:=H) c hc :=
  letI : Fact ((gaussianKernel (H:=H) c).PosSemidef) := ⟨gaussianKernel_posSemidef c hc⟩
  RKHS.kerFun (GaussianHilbert (H:=H) c hc) x 1

theorem gaussianKernelVector_inner (c : ℝ) (hc : 0<c) (x y : H) :
    ⟪gaussianKernelVector c hc x,gaussianKernelVector c hc y⟫_ℂ =
      (Real.exp (-(c*‖x-y‖^2/2)) : ℂ) := by
  let : Fact ((gaussianKernel (H:=H) c).PosSemidef) := ⟨gaussianKernel_posSemidef c hc⟩
  change ⟪RKHS.kerFun (GaussianHilbert (H:=H) c hc) x 1,
    RKHS.kerFun (GaussianHilbert (H:=H) c hc) y 1⟫_ℂ = _
  rw [← RKHS.kernel_inner,RKHS.OfKernel.kernel_ofKernel]
  change ⟪(Real.exp (-(c*‖y-x‖^2/2)) : ℂ) • (1:ℂ),(1:ℂ)⟫_ℂ = _
  rw [smul_eq_mul,mul_one,RCLike.inner_apply,one_mul,norm_sub_rev]
  exact Complex.conj_ofReal _

theorem gaussianKernelVector_norm (c : ℝ) (hc : 0<c) (x : H) :
    ‖gaussianKernelVector c hc x‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  calc
    ‖gaussianKernelVector c hc x‖^2 = RCLike.re ⟪gaussianKernelVector c hc x,gaussianKernelVector c hc x⟫_ℂ :=
      (inner_self_eq_norm_sq (𝕜:=ℂ) (gaussianKernelVector c hc x)).symm
    _ = 1 := by
      rw [gaussianKernelVector_inner]
      change (↑(Real.exp (-(c*‖x-x‖^2/2))):ℂ).re=1
      simp

end Bost.Amenable.HigsonKasparov
