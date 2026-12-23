module

public import Bost.LocallyCompact.HaarCrossedProduct
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Pointwise

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G)

omit [T2Space G] [NormedSpace ℝ A] [CompleteSpace A] in
theorem integrable_twistedConvolution_at {f k : G → A} (hf : Integrable f μ)
    (hk : Continuous k) {C : ℝ} (hC : ∀ g, ‖k g‖ ≤ C) (t : G) :
    Integrable (fun g => f g * α g (k (g⁻¹ * t))) μ := by
  have hα : Continuous fun g : G => α g (k (g⁻¹ * t)) :=
    α.continuous_uncurry.comp (continuous_id.prodMk (hk.comp (continuous_inv.mul continuous_const)))
  exact (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.mul hα.aestronglyMeasurable)
    (ae_of_all μ fun g => (norm_mul_le _ _).trans (by
      rw [α.norm_apply]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)))

omit [T2Space G] [CompleteSpace A] in
theorem continuous_twistedConvolution {f k : G → A} (hf : Integrable f μ)
    (hk : Continuous k) {C : ℝ} (hC : ∀ g, ‖k g‖ ≤ C) :
    Continuous (twistedConvolution α μ f k) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply continuousAt_of_dominated (bound := fun g => ‖f g‖ * C)
  · exact Eventually.of_forall fun s => (integrable_twistedConvolution_at α μ hf hk hC s).aestronglyMeasurable
  · apply Eventually.of_forall
    intro s
    apply ae_of_all
    intro g
    exact (norm_mul_le _ _).trans (by
      rw [α.norm_apply]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  · exact hf.norm.mul_const C
  · apply ae_of_all
    intro g
    exact (continuous_const.mul ((α.continuous g).comp
      (hk.comp (continuous_const.mul continuous_id)))).continuousAt

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [BorelSpace G] [CompleteSpace A] [α.StronglyContinuous] in
theorem support_twistedConvolution_subset {f k : G → A} :
    Function.support (twistedConvolution α μ f k) ⊆ Function.support f * Function.support k := by
  intro t ht
  by_contra hn
  apply ht
  have he : (fun g => f g * α g (k (g⁻¹ * t))) = 0 := by
    funext g
    change f g * α g (k (g⁻¹ * t)) = 0
    by_cases h : f g = 0
    · rw [h, zero_mul]
    · have hk : k (g⁻¹ * t) = 0 := by
        by_contra hk
        exact hn ⟨g, h, g⁻¹ * t, hk, mul_inv_cancel_left _ _⟩
      rw [hk, map_zero, mul_zero]
  change (∫ g, f g * α g (k (g⁻¹ * t)) ∂μ) = 0
  rw [he]
  exact integral_zero' _ _

omit [SecondCountableTopology G] [BorelSpace G] [CompleteSpace A] [α.StronglyContinuous] in
theorem hasCompactSupport_twistedConvolution {f k : G → A}
    (hf : HasCompactSupport f) (hk : HasCompactSupport k) :
    HasCompactSupport (twistedConvolution α μ f k) := by
  have hC : IsCompact (tsupport f * tsupport k) := hf.mul hk
  exact hC.of_isClosed_subset isClosed_closure (closure_minimal
    ((support_twistedConvolution_subset α μ).trans (Set.mul_subset_mul subset_closure subset_closure))
    hC.isClosed)

variable [IsMulLeftInvariant μ] [SFinite μ] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]

omit [T2Space G] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
omit [CompleteSpace A] in
theorem haarClass_twistedConvolution {f k : G → A} (hf : Integrable f μ) (hk : Integrable k μ) :
    HaarCrossedProduct.ofIntegrable (α := α) (twistedConvolution α μ f k)
      (integrable_twistedConvolution α μ hf hk) =
        HaarCrossedProduct.ofIntegrable (α := α) f hf * HaarCrossedProduct.ofIntegrable (α := α) k hk := by
  apply HaarCrossedProduct.ext
  exact (HaarCrossedProduct.coe_ofIntegrable _ _).trans ((HaarCrossedProduct.coe_mul _ _).trans
    (twistedConvolution_congr α μ (HaarCrossedProduct.coe_ofIntegrable _ _)
      (HaarCrossedProduct.coe_ofIntegrable _ _))).symm

end Bost.LocallyCompact
