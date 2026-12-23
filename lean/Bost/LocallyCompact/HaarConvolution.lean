module

public import Definitions.LocallyCompact.HaarConvolution

public import Definitions.LocallyCompact.StronglyContinuous

public import Bost.CrossedProduct.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.L1

@[expose] public section

noncomputable section
open scoped ENNReal
open Filter MeasureTheory MeasureTheory.Measure Topology

namespace Bost.IsometricAction

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

theorem continuous_uncurry (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] :
    Continuous fun z : G × A => α z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hy : ∀ᶠ z : G × A in 𝓝 x, dist z.2 x.2 < ε / 2 :=
    Metric.tendsto_nhds.mp continuous_snd.continuousAt _ (half_pos hε)
  have hx : ∀ᶠ z : G × A in 𝓝 x, dist (α z.1 x.2) (α x.1 x.2) < ε / 2 :=
    Metric.tendsto_nhds.mp
      ((StronglyContinuous.continuous_orbit (α := α) x.2).comp continuous_fst).continuousAt
      _ (half_pos hε)
  filter_upwards [hy,hx] with z hz hw
  calc
    dist (α z.1 z.2) (α x.1 x.2) ≤
        dist (α z.1 z.2) (α z.1 x.2) + dist (α z.1 x.2) (α x.1 x.2) := dist_triangle _ _ _
    _ < ε := by rw [(α.isometry z.1).dist_eq]; linarith

instance : (trivial : IsometricAction 𝕜 G A).StronglyContinuous :=
  ⟨fun _ => continuous_const⟩

end Bost.IsometricAction

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]

variable (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
variable (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

omit [NormedSpace ℝ A] [CompleteSpace A] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem stronglyMeasurable_productKernel {f k : G → A}
    (hf : AEStronglyMeasurable f μ) (hk : AEStronglyMeasurable k μ) :
    AEStronglyMeasurable (productKernel α f k) (μ.prod μ) := by
  have hfst : AEStronglyMeasurable (fun z : G × G => z.1) (μ.prod μ) :=
    measurable_fst.aestronglyMeasurable
  have hf' := hf.comp_quasiMeasurePreserving (μ := μ.prod μ) quasiMeasurePreserving_fst
  have hk' := hk.comp_quasiMeasurePreserving (μ := μ.prod μ) quasiMeasurePreserving_snd
  exact hf'.mul (α.continuous_uncurry.comp_aestronglyMeasurable (hfst.prodMk hk'))

omit [NormedSpace ℝ A] [CompleteSpace A] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem integrable_productKernel {f k : G → A} (hf : Integrable f μ) (hk : Integrable k μ) :
    Integrable (productKernel α f k) (μ.prod μ) :=
  (hf.norm.mul_prod hk.norm).mono' (stronglyMeasurable_productKernel α μ hf.1 hk.1)
    (ae_of_all _ fun z => by
      dsimp only [productKernel]
      exact (norm_mul_le _ _).trans_eq (by rw [α.norm_apply]))

omit [NormedSpace ℝ A] [CompleteSpace A] in
theorem integrable_convolutionKernel {f k : G → A} (hf : Integrable f μ) (hk : Integrable k μ) :
    Integrable (convolutionKernel α f k) (μ.prod μ) :=
  (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable
    (integrable_productKernel α μ hf hk)

omit [CompleteSpace A] in
theorem integrable_twistedConvolution {f k : G → A} (hf : Integrable f μ) (hk : Integrable k μ) :
    Integrable (twistedConvolution α μ f k) μ :=
  (integrable_convolutionKernel α μ hf hk).integral_prod_right

omit [CompleteSpace A] in
theorem norm_twistedConvolution_le {f k : G → A} (hf : Integrable f μ) (hk : Integrable k μ) :
    (∫ h, ‖twistedConvolution α μ f k h‖ ∂μ) ≤ (∫ g, ‖f g‖ ∂μ) * (∫ g, ‖k g‖ ∂μ) := by
  have hprod := integrable_productKernel α μ hf hk
  have hkern := integrable_convolutionKernel α μ hf hk
  calc
    (∫ h, ‖twistedConvolution α μ f k h‖ ∂μ) ≤
        ∫ h, ∫ g, ‖convolutionKernel α f k (g,h)‖ ∂μ ∂μ :=
      integral_mono (integrable_twistedConvolution α μ hf hk).norm hkern.norm.integral_prod_right
        (fun h => norm_integral_le_integral_norm _)
    _ = ∫ z, ‖convolutionKernel α f k z‖ ∂μ.prod μ := (integral_prod_symm _ hkern.norm).symm
    _ = ∫ z, ‖productKernel α f k z‖ ∂μ.prod μ :=
      (measurePreserving_prod_inv_mul μ μ).integral_comp
        (MeasurableEquiv.shearMulRight G).symm.measurableEmbedding
        (fun z : G × G => ‖productKernel α f k z‖)
    _ ≤ ∫ z, ‖f z.1‖ * ‖k z.2‖ ∂μ.prod μ :=
      integral_mono hprod.norm (hf.norm.mul_prod hk.norm) (fun z => by
        dsimp only [productKernel]
        exact (norm_mul_le _ _).trans_eq (by rw [α.norm_apply]))
    _ = _ := integral_prod_mul (μ := μ) (ν := μ) (fun g => ‖f g‖) (fun g => ‖k g‖)

omit [CompleteSpace A] [α.StronglyContinuous] in
theorem twistedConvolution_congr {f k f' k' : G → A}
    (hf : f =ᵐ[μ] f') (hk : k =ᵐ[μ] k') :
    twistedConvolution α μ f k =ᵐ[μ] twistedConvolution α μ f' k' := by
  have hprod : productKernel α f k =ᵐ[μ.prod μ] productKernel α f' k' := by
    filter_upwards [quasiMeasurePreserving_fst.ae hf, quasiMeasurePreserving_snd.ae hk]
      with z hz hw
    exact congrArg₂ (fun a b => a * α z.1 b) hz hw
  have hkern : convolutionKernel α f k =ᵐ[μ.prod μ] convolutionKernel α f' k' :=
    (measurePreserving_prod_inv_mul μ μ).quasiMeasurePreserving.ae hprod
  have hswap : ∀ᵐ z : G × G ∂μ.prod μ,
      convolutionKernel α f k z.swap = convolutionKernel α f' k' z.swap :=
    measurePreserving_swap.quasiMeasurePreserving.ae hkern
  filter_upwards [ae_ae_of_ae_prod hswap] with h hh
  exact integral_congr_ae hh

omit [CompleteSpace A] in
theorem twistedConvolution_add_left {f k f' : G → A}
    (hf : Integrable f μ) (hk : Integrable k μ) (hf' : Integrable f' μ) :
    twistedConvolution α μ (f + f') k =ᵐ[μ]
      twistedConvolution α μ f k + twistedConvolution α μ f' k := by
  filter_upwards [(integrable_convolutionKernel α μ hf hk).prod_left_ae,
    (integrable_convolutionKernel α μ hf' hk).prod_left_ae] with h hh hh'
  simp only [twistedConvolution, convolutionKernel, productKernel, Pi.add_apply, add_mul]
  exact integral_add hh hh'

omit [CompleteSpace A] in
theorem twistedConvolution_add_right {f k k' : G → A}
    (hf : Integrable f μ) (hk : Integrable k μ) (hk' : Integrable k' μ) :
    twistedConvolution α μ f (k + k') =ᵐ[μ]
      twistedConvolution α μ f k + twistedConvolution α μ f k' := by
  filter_upwards [(integrable_convolutionKernel α μ hf hk).prod_left_ae,
    (integrable_convolutionKernel α μ hf hk').prod_left_ae] with h hh hh'
  simp only [twistedConvolution, convolutionKernel, productKernel, Pi.add_apply, map_add, mul_add]
  exact integral_add hh hh'

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [CompleteSpace A] [α.StronglyContinuous] [μ.IsMulLeftInvariant] [SFinite μ] in
@[simp] theorem twistedConvolution_zero_left (k : G → A) : twistedConvolution α μ 0 k = 0 := by
  ext h
  simp [twistedConvolution, convolutionKernel, productKernel]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [CompleteSpace A] [α.StronglyContinuous] [μ.IsMulLeftInvariant] [SFinite μ] in
@[simp] theorem twistedConvolution_zero_right (f : G → A) : twistedConvolution α μ f 0 = 0 := by
  ext h
  simp [twistedConvolution, convolutionKernel, productKernel]

end Bost.LocallyCompact
