module

public import Bost.Almost.DiracCliffordConvolutionCommutator

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem bumpConv_add (φ : ContDiffBump (0 : V)) {f g : V → E}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (x : V) :
    bumpConv φ (fun y => f y + g y) x = bumpConv φ f x+bumpConv φ g x := by
  change (φ.normed volume ⋆[lsmul ℝ ℝ,volume] (fun y => f y + g y)) x = _
  rw [convolution_lsmul_swap]
  simp only [bumpConv,convolution_lsmul_swap,smul_add]
  exact integral_add (bumpConv_integrable φ hf x) (bumpConv_integrable φ hg x)

omit [CompleteSpace E] in
theorem bumpConv_right_deriv (φ : ContDiffBump (0 : V)) {f : V → E}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f) (x v : V) :
    fderiv ℝ (bumpConv φ f) x v = bumpConv φ (fun y => fderiv ℝ f y v) x := by
  have h1 : LocallyIntegrable (φ.normed (volume : Measure V)) volume := (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous.locallyIntegrable
  rw [(hfc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) h1 (hf.of_le (by simp)) x).fderiv]
  rw [convolution_precompR_apply (lsmul ℝ ℝ) h1 (hfc.fderiv ℝ) (hf.continuous_fderiv (by simp))]

omit [CompleteSpace E] in
theorem bumpConv_field_deriv (φ : ContDiffBump (0 : V)) (A : V → E →L[ℝ] E)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (w : V → ℝ) (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w) (hwc : HasCompactSupport w)
    (f : V → E) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (x v : V) :
    fderiv ℝ (bumpConv φ (fun y => A y (w y • f y))) x v =
      bumpConv φ (fun y => w y • A y (fderiv ℝ f y v)) x +
      bumpConv φ (fun y => (fderiv ℝ w y v) • A y (f y) + w y • (fderiv ℝ A y v) (f y)) x := by
  let g := fun y => A y (w y • f y)
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := hA.clm_apply (hw.smul hf)
  have hgc : HasCompactSupport g := hwc.mono fun y hy hz =>
    hy (by dsimp [g]; rw [hz,zero_smul,map_zero])
  rw [bumpConv_right_deriv φ hg hgc x v]
  have he : (fun y => fderiv ℝ g y v) =
      (fun y => w y • A y (fderiv ℝ f y v) +
        ((fderiv ℝ w y v) • A y (f y) + w y • (fderiv ℝ A y v) (f y))) := by
    funext y
    unfold g
    have hwi : DifferentiableAt ℝ (fun z => w z • f z) y := (hw.smul hf).differentiable (by simp) y
    rw [fderiv_clm_apply (hA.differentiable (by simp) y) hwi,
      fderiv_fun_smul (hw.differentiable (by simp) y) (hf.differentiable (by simp) y)]
    simp only [add_apply,comp_apply,flip_apply,smulRight_apply,smul_apply,map_add,map_smul]
    abel
  rw [he]
  apply bumpConv_add
  · exact (hw.continuous.smul (hA.continuous.clm_apply ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))).locallyIntegrable
  · exact ((((hw.continuous_fderiv (by simp)).clm_apply continuous_const).smul
      (hA.continuous.clm_apply hf.continuous)).add
      (hw.continuous.smul (((hA.continuous_fderiv (by simp)).clm_apply continuous_const).clm_apply hf.continuous))).locallyIntegrable

omit [CompleteSpace E] in
theorem directionalSmoothing_defect (φ : ContDiffBump (0 : V)) (A : V → E →L[ℝ] E)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (m w : V → ℝ) (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m)
    (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w) (hwc : HasCompactSupport w)
    (f : V → E) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (x v : V) :
    A x (fderiv ℝ (fun y => m y • bumpConv φ (fun z => w z • f z) y) x v) -
      m x • bumpConv φ (fun y => w y • A y (fderiv ℝ f y v)) x =
      (fderiv ℝ m x v) • A x (bumpConv φ (fun y => w y • f y) x) +
      m x • fderiv ℝ (fun y => A y (bumpConv φ (fun z => w z • f z) y) -
        bumpConv φ (fun z => A z (w z • f z)) y) x v -
      m x • (fderiv ℝ A x v) (bumpConv φ (fun y => w y • f y) x) +
      m x • bumpConv φ (fun y => (fderiv ℝ w y v) • A y (f y) +
        w y • (fderiv ℝ A y v) (f y)) x := by
  let g := fun y => w y • f y
  have hg : LocallyIntegrable g volume := (hw.continuous.smul hf.continuous).locallyIntegrable
  have hAg : LocallyIntegrable (fun y => A y (g y)) volume :=
    (hA.continuous.clm_apply (hw.continuous.smul hf.continuous)).locallyIntegrable
  have h₁ := (bumpConv_smooth φ hg).differentiable (by simp) x
  have h₂ := (bumpConv_smooth φ hAg).differentiable (by simp) x
  have h₃ := (hA.differentiable (by simp) x).clm_apply h₁
  rw [fderiv_fun_smul (hm.differentiable (by simp) x) h₁,fderiv_fun_sub h₃ h₂,
    fderiv_clm_apply (hA.differentiable (by simp) x) h₁]
  simp only [add_apply,comp_apply,flip_apply,smulRight_apply,smul_apply,sub_apply,map_add,map_smul]
  rw [bumpConv_field_deriv φ A hA w hw hwc f hf x v]
  simp only [smul_sub,smul_add]
  abel

end Bost.Lafforgue
