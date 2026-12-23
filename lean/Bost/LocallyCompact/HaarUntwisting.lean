module

public import Bost.LocallyCompact.HaarCrossedProduct

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [CompleteSpace A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    {α β : IsometricAction 𝕜 G A} [α.StronglyContinuous] [β.StronglyContinuous]

structure CoefficientUntwisting (α β : IsometricAction 𝕜 G A) where
  transform : G → A ≃ₗᵢ[𝕜] A
  continuous_apply : Continuous fun z : G × A => transform z.1 z.2
  continuous_symm : Continuous fun z : G × A => (transform z.1).symm z.2
  product (g h : G) (a b : A) : transform (g * h) (a * α g b) = transform g a * β g (transform h b)

namespace CoefficientUntwisting

variable (T : CoefficientUntwisting α β)

def symm : CoefficientUntwisting β α where
  transform g := (T.transform g).symm
  continuous_apply := T.continuous_symm
  continuous_symm := T.continuous_apply
  product g h a b := by
    apply (T.transform (g*h)).injective
    simp only [LinearIsometryEquiv.apply_symm_apply, T.product]

def onRepresentative (f : G → A) (g : G) : A := T.transform g (f g)

variable (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

omit [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [α.StronglyContinuous] [β.StronglyContinuous] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem integrable_onRepresentative {f : G → A} (hf : Integrable f μ) :
    Integrable (T.onRepresentative f) μ := by
  have hm : AEStronglyMeasurable (T.onRepresentative f) μ :=
    T.continuous_apply.comp_aestronglyMeasurable (measurable_id.aestronglyMeasurable.prodMk hf.1)
  exact hf.norm.mono' hm (ae_of_all _ fun g => (T.transform g).norm_map (f g) |>.le)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [α.StronglyContinuous] [β.StronglyContinuous] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem onRepresentative_congr {f f' : G → A} (hf : f =ᵐ[μ] f') :
    T.onRepresentative f =ᵐ[μ] T.onRepresentative f' := hf.mono fun g hg => congrArg (T.transform g) hg

omit [CompleteSpace A] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [β.StronglyContinuous] in
theorem onRepresentative_convolution {f k : G → A} (hf : Integrable f μ) (hk : Integrable k μ) :
    T.onRepresentative (twistedConvolution α μ f k) =ᵐ[μ]
      twistedConvolution β μ (T.onRepresentative f) (T.onRepresentative k) := by
  filter_upwards [(integrable_convolutionKernel α μ hf hk).prod_left_ae] with g hg
  change (T.transform g).toContinuousLinearEquiv (∫ h, convolutionKernel α f k (h,g) ∂μ) = _
  rw [← (T.transform g).toContinuousLinearEquiv.integral_comp_comm (fun h => convolutionKernel α f k (h,g))]
  apply integral_congr_ae (ae_of_all _ fun h => ?_)
  change T.transform g (f h * α h (k (h⁻¹ * g))) =
    T.transform h (f h) * β h (T.transform (h⁻¹ * g) (k (h⁻¹ * g)))
  simpa only [mul_inv_cancel_left] using T.product h (h⁻¹ * g) (f h) (k (h⁻¹ * g))

def onHaar (f : HaarCrossedProduct α μ) : HaarCrossedProduct β μ :=
  HaarCrossedProduct.ofIntegrable (T.onRepresentative f) (T.integrable_onRepresentative μ f.integrable)

omit [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [α.StronglyContinuous] [β.StronglyContinuous] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem coe_onHaar (f : HaarCrossedProduct α μ) : T.onHaar μ f =ᵐ[μ] T.onRepresentative f :=
  HaarCrossedProduct.coe_ofIntegrable _ _

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
omit [CompleteSpace A] in
theorem onHaar_mul (f k : HaarCrossedProduct α μ) : T.onHaar μ (f * k) = T.onHaar μ f * T.onHaar μ k := by
  apply HaarCrossedProduct.ext
  calc
    T.onHaar μ (f*k) =ᵐ[μ] T.onRepresentative (twistedConvolution α μ f k) :=
      (T.coe_onHaar μ _).trans (T.onRepresentative_congr μ (HaarCrossedProduct.coe_mul f k))
    _ =ᵐ[μ] twistedConvolution β μ (T.onRepresentative f) (T.onRepresentative k) :=
      T.onRepresentative_convolution μ f.integrable k.integrable
    _ =ᵐ[μ] (T.onHaar μ f * T.onHaar μ k : HaarCrossedProduct β μ) :=
      ((HaarCrossedProduct.coe_mul _ _).trans (twistedConvolution_congr β μ
        (T.coe_onHaar μ f) (T.coe_onHaar μ k))).symm

omit [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [α.StronglyContinuous] [β.StronglyContinuous] [μ.IsMulLeftInvariant]
    [SFinite μ] in
theorem onHaar_symm (f : HaarCrossedProduct α μ) : T.symm.onHaar μ (T.onHaar μ f) = f := by
  apply HaarCrossedProduct.ext
  calc
    T.symm.onHaar μ (T.onHaar μ f) =ᵐ[μ] T.symm.onRepresentative (T.onRepresentative f) :=
      (T.symm.coe_onHaar μ _).trans (T.symm.onRepresentative_congr μ (T.coe_onHaar μ f))
    _ =ᵐ[μ] f := ae_of_all _ fun g => (T.transform g).symm_apply_apply (f g)

def onHaarEquiv : HaarCrossedProduct α μ ≃ₗᵢ[𝕜] HaarCrossedProduct β μ where
  toFun := T.onHaar μ
  invFun := T.symm.onHaar μ
  left_inv := T.onHaar_symm μ
  right_inv f := T.symm.onHaar_symm μ f
  map_add' f k := by
    apply HaarCrossedProduct.ext
    filter_upwards [T.coe_onHaar μ (f+k), HaarCrossedProduct.coe_add f k,
      HaarCrossedProduct.coe_add (T.onHaar μ f) (T.onHaar μ k), T.coe_onHaar μ f, T.coe_onHaar μ k]
      with g hg hadd hs hf hk
    rw [hg, hs]
    simp only [onRepresentative, Pi.add_apply] at hadd hf hk ⊢
    rw [hadd, hf, hk, map_add]
  map_smul' c f := by
    apply HaarCrossedProduct.ext
    filter_upwards [T.coe_onHaar μ (c • f), HaarCrossedProduct.coe_smul c f,
      HaarCrossedProduct.coe_smul c (T.onHaar μ f), T.coe_onHaar μ f] with g hg hs ht hf
    change T.onHaar μ (c • f) g = (c • T.onHaar μ f) g
    rw [hg, ht]
    simp only [onRepresentative, Pi.smul_apply] at hs hf ⊢
    rw [hs, hf, map_smul]
  norm_map' f := by
    change ‖T.onHaar μ f‖ = ‖f‖
    rw [HaarCrossedProduct.norm_eq, HaarCrossedProduct.norm_eq f]
    apply integral_congr_ae
    filter_upwards [T.coe_onHaar μ f] with g hg
    rw [hg]
    exact (T.transform g).norm_map _

omit [IsScalarTower ℝ 𝕜 A] in
theorem onHaarEquiv_mul (f k : HaarCrossedProduct α μ) :
    T.onHaarEquiv μ (f*k) = T.onHaarEquiv μ f * T.onHaarEquiv μ k := T.onHaar_mul μ f k

end CoefficientUntwisting
end Bost.LocallyCompact
