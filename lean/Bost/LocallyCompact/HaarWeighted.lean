module

public import Bost.Analytic.WeightedAction
public import Bost.LocallyCompact.HaarConvolution

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory MeasureTheory.Measure
open Bost.Analytic

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

def weightedRepresentative (L : ContinuousLength G) (f : G → A) (g : G) : A :=
  L.weight g • f g

def weightedNorm (L : ContinuousLength G) (f : G → A) : ℝ :=
  ∫ g, ‖weightedRepresentative L f g‖ ∂μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [CompleteSpace A] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem integrable_of_weightedRepresentative {L : ContinuousLength G} {f : G → A}
    (hf : AEStronglyMeasurable f μ) (hw : Integrable (weightedRepresentative L f) μ) :
    Integrable f μ := by
  apply hw.mono hf
  apply ae_of_all
  intro g
  have h : 1 ≤ L.weight g := Real.one_le_exp_iff.mpr (L.nonneg g)
  rw [weightedRepresentative, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one h)]
  exact le_mul_of_one_le_left (norm_nonneg _) h

private def weightedEndpointKernel (L : ContinuousLength G) (f k : G → A) (z : G × G) : A :=
  L.weight (z.1 * z.2) • productKernel α f k z

omit [CompleteSpace A] [μ.IsMulLeftInvariant] [SFinite μ] in
private theorem integrable_weightedEndpointKernel (L : ContinuousLength G) {f k : G → A}
    (hf : Integrable f μ) (hk : Integrable k μ)
    (hfw : Integrable (weightedRepresentative L f) μ) (hkw : Integrable (weightedRepresentative L k) μ) :
    Integrable (weightedEndpointKernel α L f k) (μ.prod μ) := by
  have hW : AEStronglyMeasurable (fun z : G × G => L.weight (z.1 * z.2)) (μ.prod μ) :=
    (Real.continuous_exp.comp (L.continuous_toFun.comp continuous_mul)).aestronglyMeasurable
  refine (hfw.norm.mul_prod hkw.norm).mono'
    (hW.smul (stronglyMeasurable_productKernel α μ hf.1 hk.1)) (ae_of_all _ fun z => ?_)
  have hw (g : G) : 0 ≤ L.weight g := (Real.exp_pos (L g)).le
  simp only [weightedEndpointKernel, productKernel, weightedRepresentative, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (hw (z.1 * z.2)), abs_of_nonneg (hw z.1), abs_of_nonneg (hw z.2)]
  calc
    L.weight (z.1 * z.2) * ‖f z.1 * α z.1 (k z.2)‖ ≤
        (L.weight z.1 * L.weight z.2) * (‖f z.1‖ * ‖k z.2‖) :=
      mul_le_mul (L.weight_mul_le z.1 z.2) (by rw [← α.norm_apply z.1 (k z.2)]; exact norm_mul_le _ _)
        (norm_nonneg _) (mul_nonneg (hw z.1) (hw z.2))
    _ = _ := by ring

omit [CompleteSpace A] in
private theorem integrable_weightedConvolutionKernel (L : ContinuousLength G) {f k : G → A}
    (hf : Integrable f μ) (hk : Integrable k μ)
    (hfw : Integrable (weightedRepresentative L f) μ) (hkw : Integrable (weightedRepresentative L k) μ) :
    Integrable (fun z : G × G => L.weight z.2 • convolutionKernel α f k z) (μ.prod μ) := by
  have h := (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable
    (integrable_weightedEndpointKernel α μ L hf hk hfw hkw)
  simpa only [weightedEndpointKernel, convolutionKernel, Function.comp_def, mul_inv_cancel_left] using h

omit [CompleteSpace A] in
theorem integrable_weighted_twistedConvolution (L : ContinuousLength G) {f k : G → A}
    (hf : Integrable f μ) (hk : Integrable k μ)
    (hfw : Integrable (weightedRepresentative L f) μ) (hkw : Integrable (weightedRepresentative L k) μ) :
    Integrable (weightedRepresentative L (twistedConvolution α μ f k)) μ := by
  refine (integrable_weightedConvolutionKernel α μ L hf hk hfw hkw).integral_prod_right.congr ?_
  exact ae_of_all _ fun h => integral_smul (L.weight h) _

omit [CompleteSpace A] in
theorem weightedNorm_twistedConvolution_le (L : ContinuousLength G) {f k : G → A}
    (hf : Integrable f μ) (hk : Integrable k μ)
    (hfw : Integrable (weightedRepresentative L f) μ) (hkw : Integrable (weightedRepresentative L k) μ) :
    weightedNorm μ L (twistedConvolution α μ f k) ≤ weightedNorm μ L f * weightedNorm μ L k := by
  let F (z : G × G) := L.weight z.2 • convolutionKernel α f k z
  have hF : Integrable F (μ.prod μ) := integrable_weightedConvolutionKernel α μ L hf hk hfw hkw
  have hF' := integrable_weightedEndpointKernel α μ L hf hk hfw hkw
  unfold weightedNorm
  calc
    _ ≤ ∫ h, ∫ g, ‖F (g,h)‖ ∂μ ∂μ := by
      apply integral_mono (integrable_weighted_twistedConvolution α μ L hf hk hfw hkw).norm
        hF.norm.integral_prod_right
      intro h
      change ‖L.weight h • (∫ g, convolutionKernel α f k (g,h) ∂μ)‖ ≤ _
      rw [← integral_smul]
      exact norm_integral_le_integral_norm _
    _ = ∫ z, ‖F z‖ ∂μ.prod μ := (integral_prod_symm _ hF.norm).symm
    _ = ∫ z, ‖weightedEndpointKernel α L f k z‖ ∂μ.prod μ := by
      have h := (measurePreserving_prod_inv_mul μ μ).integral_comp
        (MeasurableEquiv.shearMulRight G).symm.measurableEmbedding
        (fun z : G × G => ‖weightedEndpointKernel α L f k z‖)
      simpa only [F, weightedEndpointKernel, convolutionKernel, mul_inv_cancel_left] using h
    _ ≤ ∫ z, ‖weightedRepresentative L f z.1‖ * ‖weightedRepresentative L k z.2‖ ∂μ.prod μ := by
      apply integral_mono hF'.norm (hfw.norm.mul_prod hkw.norm)
      intro z
      have hw (g : G) : 0 ≤ L.weight g := (Real.exp_pos (L g)).le
      simp only [weightedEndpointKernel, productKernel, weightedRepresentative, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (hw (z.1 * z.2)), abs_of_nonneg (hw z.1), abs_of_nonneg (hw z.2)]
      calc
        L.weight (z.1 * z.2) * ‖f z.1 * α z.1 (k z.2)‖ ≤
            (L.weight z.1 * L.weight z.2) * (‖f z.1‖ * ‖k z.2‖) :=
          mul_le_mul (L.weight_mul_le z.1 z.2)
            (by rw [← α.norm_apply z.1 (k z.2)]; exact norm_mul_le _ _)
            (norm_nonneg _) (mul_nonneg (hw z.1) (hw z.2))
        _ = _ := by ring
    _ = _ := integral_prod_mul (fun g => ‖weightedRepresentative L f g‖)
      (fun g => ‖weightedRepresentative L k g‖)

end Bost.LocallyCompact
