module

public import Bost.Almost.DiracCliffordDirectionalSmoothing

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem scalar_bumpConv_nonneg (φ : ContDiffBump (0 : V)) (f : V → E) (x : V) :
    0 ≤ bumpConv φ (fun y => ‖f y‖) x := by
  apply integral_nonneg
  intro y
  exact mul_nonneg (φ.nonneg_normed _) (norm_nonneg _)

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem scalar_bumpConv_norm_le (φ : ContDiffBump (0 : V)) {f g : V → E}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (M : ℝ) (h : ∀ y, ‖g y‖ ≤ M*‖f y‖) (x : V) :
    bumpConv φ (fun y => ‖g y‖) x ≤ M*bumpConv φ (fun y => ‖f y‖) x := by
  have hfn : LocallyIntegrable (fun y => ‖f y‖) volume :=
    locallyIntegrable_iff.mpr fun K hK => (hf.integrableOn_isCompact hK).norm
  have hgn : LocallyIntegrable (fun y => ‖g y‖) volume :=
    locallyIntegrable_iff.mpr fun K hK => (hg.integrableOn_isCompact hK).norm
  have hfi : Integrable (fun y => φ.normed volume (x-y)*‖f y‖) volume := bumpConv_integrable φ hfn x
  have hgi : Integrable (fun y => φ.normed volume (x-y)*‖g y‖) volume := bumpConv_integrable φ hgn x
  change (φ.normed volume ⋆[lsmul ℝ ℝ,volume] (fun y => ‖g y‖)) x ≤
    M*((φ.normed volume ⋆[lsmul ℝ ℝ,volume] (fun y => ‖f y‖)) x)
  rw [convolution_lsmul_swap,convolution_lsmul_swap,← integral_const_mul]
  exact integral_mono hgi (hfi.const_mul M) fun y => by
    change φ.normed volume (x-y)*‖g y‖ ≤ M*(φ.normed volume (x-y)*‖f y‖)
    exact (mul_le_mul_of_nonneg_left (h y) (φ.nonneg_normed _)).trans_eq (by ring)

omit [CompleteSpace E] in
theorem bumpConv_norm_le_mul (φ : ContDiffBump (0 : V)) {f g : V → E}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (M : ℝ) (h : ∀ y, ‖g y‖ ≤ M*‖f y‖) (x : V) :
    ‖bumpConv φ g x‖ ≤ M*bumpConv φ (fun y => ‖f y‖) x := by
  apply (bumpConv_norm_le φ (f := g) x).trans
  change _ ≤ M*bumpConv φ (fun y => ‖f y‖) x
  rw [show (∫ y, φ.normed volume (x-y)*‖g y‖ ∂volume) = bumpConv φ (fun y => ‖g y‖) x by
    change _ = (φ.normed volume ⋆[lsmul ℝ ℝ,volume] (fun y => ‖g y‖)) x
    rw [convolution_lsmul_swap]; rfl]
  exact scalar_bumpConv_norm_le φ hf hg M h x

end Bost.Lafforgue
