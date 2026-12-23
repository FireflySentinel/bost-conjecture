module

public import Definitions.LocallyCompact.StronglyContinuous

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter MeasureTheory MeasureTheory.Measure Topology

namespace Bost.IsometricAction

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

def continuousUncurried (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] : C(G × A, A) where
  toFun z := α z.1 z.2
  continuous_toFun := by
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
      _ < ε := by rw [(AddMonoidHomClass.isometry_of_norm (α z.1) (α.norm_toMonoidHom z.1)).dist_eq]; linarith

end Bost.IsometricAction

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]

variable (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
variable (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

def productKernel (f k : G → A) (z : G × G) : A := f z.1 * α z.1 (k z.2)

def convolutionKernel (f k : G → A) (z : G × G) : A :=
  productKernel α f k (z.1, z.1⁻¹ * z.2)

def twistedConvolution (f k : G → A) (h : G) : A := ∫ g, convolutionKernel α f k (g,h) ∂μ

def integrableProductKernel {f k : G → A} (hf : Integrable f μ) (hk : Integrable k μ) :
    {F : G × G → A // Integrable F (μ.prod μ)} := by
  refine ⟨productKernel α f k, ?_⟩
  have hfst : AEStronglyMeasurable (fun z : G × G => z.1) (μ.prod μ) :=
    measurable_fst.aestronglyMeasurable
  have hf' := hf.1.comp_quasiMeasurePreserving (μ := μ.prod μ) quasiMeasurePreserving_fst
  have hk' := hk.1.comp_quasiMeasurePreserving (μ := μ.prod μ) quasiMeasurePreserving_snd
  have hmeas : AEStronglyMeasurable (productKernel α f k) (μ.prod μ) :=
    hf'.mul (α.continuousUncurried.continuous.comp_aestronglyMeasurable (hfst.prodMk hk'))
  exact (hf.norm.mul_prod hk.norm).mono' hmeas (ae_of_all _ fun z => by
    dsimp only [productKernel]
    exact (norm_mul_le _ _).trans_eq (by rw [α.norm_toMonoidHom]))

def integrableConvolutionKernel {f k : G → A} (hf : Integrable f μ) (hk : Integrable k μ) :
    {F : G × G → A // Integrable F (μ.prod μ)} :=
  let K := integrableProductKernel α μ hf hk
  ⟨fun z => K.val (z.1, z.1⁻¹ * z.2),
    (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable K.property⟩

structure L1Convolution (α : IsometricAction 𝕜 G A) (μ : Measure G) where
  mul : Lp A 1 μ → Lp A 1 μ → Lp A 1 μ
  coe_mul (a b : Lp A 1 μ) (f k : G → A) (hf : a =ᵐ[μ] f) (hk : b =ᵐ[μ] k) :
    mul a b =ᵐ[μ] twistedConvolution α μ f k
  norm_mul_le (a b : Lp A 1 μ) : ‖mul a b‖ ≤ ‖a‖ * ‖b‖

def l1Convolution : L1Convolution α μ := by
  let conv (a b : Lp A 1 μ) : Lp A 1 μ :=
    let K := integrableConvolutionKernel α μ (L1.integrable_coeFn a) (L1.integrable_coeFn b)
    (memLp_one_iff_integrable.mpr K.property.integral_prod_right).toLp (fun h => ∫ g, K.val (g,h) ∂μ)
  have hconv (a b : Lp A 1 μ) :
      conv a b =ᵐ[μ] twistedConvolution α μ a b := MemLp.coeFn_toLp _
  refine ⟨conv, ?_, ?_⟩
  · intro a b f' k' hf hk
    refine (hconv a b).trans ?_
    let f : G → A := a
    let k : G → A := b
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
  · intro a b
    let f : G → A := a
    let k : G → A := b
    have hf : Integrable f μ := L1.integrable_coeFn a
    have hk : Integrable k μ := L1.integrable_coeFn b
    have hprod : Integrable (productKernel α f k) (μ.prod μ) :=
      (integrableProductKernel α μ hf hk).property
    have hkern : Integrable (convolutionKernel α f k) (μ.prod μ) :=
      (integrableConvolutionKernel α μ hf hk).property
    have hFun : Integrable (twistedConvolution α μ f k) μ := hkern.integral_prod_right
    rw [L1.norm_eq_integral_norm (conv a b), L1.norm_eq_integral_norm a, L1.norm_eq_integral_norm b]
    rw [integral_congr_ae ((hconv a b).mono fun _ he => congrArg norm he)]
    calc
      (∫ h, ‖twistedConvolution α μ f k h‖ ∂μ) ≤
          ∫ h, ∫ g, ‖convolutionKernel α f k (g,h)‖ ∂μ ∂μ :=
        integral_mono hFun.norm hkern.norm.integral_prod_right (fun _ => norm_integral_le_integral_norm _)
      _ = ∫ z, ‖convolutionKernel α f k z‖ ∂μ.prod μ := (integral_prod_symm _ hkern.norm).symm
      _ = ∫ z, ‖productKernel α f k z‖ ∂μ.prod μ :=
        (measurePreserving_prod_inv_mul μ μ).integral_comp
          (MeasurableEquiv.shearMulRight G).symm.measurableEmbedding
          (fun z : G × G => ‖productKernel α f k z‖)
      _ ≤ ∫ z, ‖f z.1‖ * ‖k z.2‖ ∂μ.prod μ :=
        integral_mono hprod.norm (hf.norm.mul_prod hk.norm) (fun z => by
          dsimp only [productKernel]
          exact (norm_mul_le _ _).trans_eq (by rw [α.norm_toMonoidHom]))
      _ = _ := integral_prod_mul (μ := μ) (ν := μ) (fun g => ‖f g‖) (fun g => ‖k g‖)

end Bost.LocallyCompact
