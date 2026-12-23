module

public import Bost.Almost.DiracCliffordMollifier

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev bumpConv (φ : ContDiffBump (0 : V)) (f : V → E) : V → E :=
  φ.normed (volume : Measure V) ⋆[lsmul ℝ ℝ,volume] f

omit [CompleteSpace E] in
theorem bumpConv_integrable (φ : ContDiffBump (0 : V)) {f : V → E}
    (hf : LocallyIntegrable f volume) (x : V) : Integrable
    (fun y => φ.normed volume (x-y) • f y) volume :=
  ((φ.hasCompactSupport_normed (μ := (volume : Measure V))).convolutionExists_left (lsmul ℝ ℝ)
    (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous hf x).integrable_swap

omit [CompleteSpace E] in
theorem bumpConv_deriv_integrable (φ : ContDiffBump (0 : V)) {f : V → E}
    (hf : LocallyIntegrable f volume) (x : V) : Integrable
    (fun y => (fderiv ℝ (φ.normed volume) (x-y)).smulRight (f y)) volume :=
  (((φ.hasCompactSupport_normed (μ := (volume : Measure V))).fderiv (𝕜 := ℝ)).convolutionExists_left
    (smulRightL ℝ V E) ((φ.contDiff_normed (μ := (volume : Measure V)) (n := 1)).continuous_fderiv one_ne_zero) hf x).integrable_swap

omit [CompleteSpace E] in
theorem bumpConv_smooth (φ : ContDiffBump (0 : V)) {f : V → E}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bumpConv φ f) :=
  (φ.hasCompactSupport_normed (μ := (volume : Measure V))).contDiff_convolution_left (lsmul ℝ ℝ)
    (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)) hf

theorem bumpConv_deriv_apply (φ : ContDiffBump (0 : V)) {f : V → E}
    (hf : LocallyIntegrable f volume) (x v : V) :
    fderiv ℝ (bumpConv φ f) x v =
      ∫ y, fderiv ℝ (φ.normed volume) (x-y) v • f y ∂volume := by
  rw [normalizedBump_conv_fderiv φ hf x]
  exact ((ContinuousLinearMap.apply ℝ E v).integral_comp_comm (bumpConv_deriv_integrable φ hf x)).symm

omit [CompleteSpace E] in
theorem bumpConv_norm_le (φ : ContDiffBump (0 : V)) {f : V → E}
    (x : V) :
    ‖bumpConv φ f x‖ ≤ ∫ y, φ.normed volume (x-y) * ‖f y‖ ∂volume := by
  change ‖(φ.normed volume ⋆[lsmul ℝ ℝ,volume] f) x‖ ≤ _
  rw [convolution_lsmul_swap]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change ‖φ.normed volume (x-y) • f y‖ = _
    rw [norm_smul,Real.norm_of_nonneg (φ.nonneg_normed _)]

theorem bumpConv_commutator_deriv (φ : ContDiffBump (0 : V))
    (A : V → E →L[ℝ] E) (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    {f : V → E} (hf : LocallyIntegrable f volume) (hAf : LocallyIntegrable (fun y => A y (f y)) volume)
    (x v : V) :
    fderiv ℝ (fun y => A y (bumpConv φ f y)-bumpConv φ (fun z => A z (f z)) y) x v =
      fderiv ℝ A x v (bumpConv φ f x) +
        ∫ y, fderiv ℝ (φ.normed volume) (x-y) v • (A x-A y) (f y) ∂volume := by
  have hAd := hA.differentiable (by simp) x
  have hfd := (bumpConv_smooth φ hf).differentiable (by simp) x
  have hAfd := (bumpConv_smooth φ hAf).differentiable (by simp) x
  rw [fderiv_fun_sub (hAd.clm_apply hfd) hAfd,fderiv_clm_apply hAd hfd]
  simp only [sub_apply,add_apply,comp_apply,flip_apply,bumpConv_deriv_apply φ hf x v,bumpConv_deriv_apply φ hAf x v]
  let g := fun y => fderiv ℝ (φ.normed volume) (x-y) v • f y
  let gA := fun y => fderiv ℝ (φ.normed volume) (x-y) v • A y (f y)
  have hg : Integrable g volume := (ContinuousLinearMap.apply ℝ E v).integrable_comp (bumpConv_deriv_integrable φ hf x)
  have hgA : Integrable gA volume := (ContinuousLinearMap.apply ℝ E v).integrable_comp (bumpConv_deriv_integrable φ hAf x)
  rw [← (A x).integral_comp_comm hg]
  change (∫ y, A x (g y) ∂volume) + _ - (∫ y, gA y ∂volume) = _
  rw [add_comm (∫ y, A x (g y) ∂volume),add_sub_assoc,← integral_sub ((A x).integrable_comp hg) hgA]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    simp only [g,gA,map_smul,smul_sub]


theorem bumpConv_commutator_deriv_bound (r : ℝ) (hr : 0 < r)
    (B : ℝ)
    (hmajor : ∀ z : V, ‖z‖ * ‖fderiv ℝ ((GraphCutoff.scaledBump (V := V) r hr).normed volume) z‖ ≤
        B * (GraphCutoff.scaledBump (V := V) (2*r) (by positivity)).normed volume z)
    (A : V → E →L[ℝ] E) (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (L : ℝ) (hL : 0 ≤ L) (hD : ∀ x, ‖fderiv ℝ A x‖ ≤ L) (hLip : ∀ x y, ‖A x-A y‖ ≤ L*‖x-y‖)
    {f : V → E} (hf : LocallyIntegrable f volume) (hAf : LocallyIntegrable (fun y => A y (f y)) volume)
    (x v : V) :
    ‖fderiv ℝ (fun y => A y (bumpConv (GraphCutoff.scaledBump r hr) f y)-
      bumpConv (GraphCutoff.scaledBump r hr) (fun z => A z (f z)) y) x v‖ ≤
      L * ‖v‖ * bumpConv (GraphCutoff.scaledBump r hr) (fun y => ‖f y‖) x +
      L * ‖v‖ * B * bumpConv (GraphCutoff.scaledBump (2*r) (by positivity)) (fun y => ‖f y‖) x := by
  let φ := GraphCutoff.scaledBump (V := V) r hr
  let ψ := GraphCutoff.scaledBump (V := V) (2*r) (by positivity)
  have h1 : ‖fderiv ℝ A x v (bumpConv φ f x)‖ ≤ L*‖v‖*bumpConv φ (fun y => ‖f y‖) x := by
    have h := bumpConv_norm_le φ (f := f) x
    rw [show (∫ y, φ.normed volume (x-y)*‖f y‖ ∂volume) = bumpConv φ (fun y => ‖f y‖) x by
      change _ = (φ.normed volume ⋆[lsmul ℝ ℝ,volume] (fun y => ‖f y‖)) x
      rw [convolution_lsmul_swap]; rfl] at h
    exact ((fderiv ℝ A x v).le_opNorm _).trans
      (mul_le_mul (((fderiv ℝ A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _)))
        h (norm_nonneg _) (by positivity))
  have hfn : LocallyIntegrable (fun y => ‖f y‖) volume := locallyIntegrable_iff.mpr fun K hK => (hf.integrableOn_isCompact hK).norm
  have hgi : Integrable (fun y : V => ψ.normed volume (x-y)*‖f y‖) volume :=
    bumpConv_integrable ψ hfn x
  have h2 : ‖∫ y, fderiv ℝ (φ.normed volume) (x-y) v • (A x-A y) (f y) ∂volume‖ ≤
      L*‖v‖*B*bumpConv ψ (fun y => ‖f y‖) x := by
    have h := norm_integral_le_of_norm_le (f := fun y => fderiv ℝ (φ.normed volume) (x-y) v • (A x-A y) (f y))
      (hgi.const_mul (L*‖v‖*B)) (ae_of_all _ fun y => by
        rw [norm_smul]
        calc
          _ ≤ (‖fderiv ℝ (φ.normed volume) (x-y)‖*‖v‖)*((L*‖x-y‖)*‖f y‖) :=
            mul_le_mul ((fderiv ℝ (φ.normed volume) (x-y)).le_opNorm _)
              (((A x-A y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hLip x y) (norm_nonneg _)))
              (norm_nonneg _) (by positivity)
          _ = (L*‖v‖)*(‖x-y‖*‖fderiv ℝ (φ.normed volume) (x-y)‖)*‖f y‖ := by ring
          _ ≤ (L*‖v‖)*(B*ψ.normed volume (x-y))*‖f y‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmajor _) (by positivity)) (norm_nonneg _)
          _ = _ := by ring)
    refine h.trans_eq ?_
    rw [integral_const_mul]
    change _ = L*‖v‖*B*((ψ.normed volume ⋆[lsmul ℝ ℝ,volume] (fun y => ‖f y‖)) x)
    rw [convolution_lsmul_swap]
    rfl
  rw [bumpConv_commutator_deriv φ A hA hf hAf x v]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end Bost.Lafforgue
