module

public import Bost.LocallyCompact.HaarAssociativity
public import Bost.LocallyCompact.HaarCrossedProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public section

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G)
    [IsProbabilityMeasure μ] [IsMulLeftInvariant μ]

def compactHaarConvolution (f k : C(G, A)) : C(G, A) := by
  refine ⟨twistedConvolution α μ f k, ?_⟩
  rw [continuous_iff_continuousAt]
  intro t
  apply continuousAt_of_dominated (bound := fun _ : G => ‖f‖ * ‖k‖)
  · exact Eventually.of_forall fun s =>
      ((f.continuous.mul (α.continuous_uncurry.comp
        (continuous_id.prodMk (k.continuous.comp (continuous_inv.mul continuous_const)))))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro s
    apply ae_of_all
    intro g
    change ‖f g * α g (k (g⁻¹ * s))‖ ≤ ‖f‖ * ‖k‖
    calc
      _ ≤ ‖f g‖ * ‖α g (k (g⁻¹ * s))‖ := norm_mul_le _ _
      _ ≤ ‖f‖ * ‖k‖ := by
        rw [α.norm_apply]
        exact mul_le_mul (f.norm_coe_le_norm g) (k.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  · exact integrable_const _
  · apply ae_of_all
    intro g
    exact (continuous_const.mul ((α.continuous g).comp
      (k.continuous.comp (continuous_const.mul continuous_id)))).continuousAt

omit [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [μ.IsMulLeftInvariant] in
@[simp] theorem compactHaarConvolution_apply (f k : C(G, A)) (x : G) :
    compactHaarConvolution α μ f k x = ∫ g, f g * α g (k (g⁻¹ * x)) ∂μ := rfl

omit [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [μ.IsMulLeftInvariant] in
theorem norm_compactHaarConvolution_le (f k : C(G, A)) :
    ‖compactHaarConvolution α μ f k‖ ≤ ‖f‖ * ‖k‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg k))).mpr
  intro x
  rw [compactHaarConvolution_apply]
  have hb : ∀ᵐ g ∂μ, ‖f g * α g (k (g⁻¹ * x))‖ ≤ ‖f‖ * ‖k‖ := ae_of_all μ fun g =>
    (norm_mul_le _ _).trans (mul_le_mul (f.norm_coe_le_norm g)
      ((α.norm_apply _ _).trans_le (k.norm_coe_le_norm _)) (norm_nonneg _) (norm_nonneg _))
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb

def compactHaarClass (f : C(G, A)) : HaarCrossedProduct α μ := ContinuousMap.toLp 1 μ 𝕜 f

omit [IsTopologicalGroup G] [NormedSpace ℝ A] [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [α.StronglyContinuous] [μ.IsMulLeftInvariant] in
theorem compactHaarClass_ae (f : C(G, A)) : (compactHaarClass α μ f : G → A) =ᵐ[μ] (f : G → A) :=
  ContinuousMap.coeFn_toLp (p := 1) (μ := μ) (𝕜 := 𝕜) f

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
omit [CompleteSpace A] in
@[simp] theorem compactHaarClass_mul (f k : C(G, A)) :
    compactHaarClass α μ (compactHaarConvolution α μ f k) = compactHaarClass α μ f * compactHaarClass α μ k := by
  apply HaarCrossedProduct.ext
  calc
    _ =ᵐ[μ] twistedConvolution α μ f k := compactHaarClass_ae α μ _
    _ =ᵐ[μ] _ := ((HaarCrossedProduct.coe_mul _ _).trans
      (twistedConvolution_congr α μ (compactHaarClass_ae α μ f) (compactHaarClass_ae α μ k))).symm

def compactHaarConvolutionLeft (a : HaarCrossedProduct α μ) (k : C(G, A)) : C(G, A) := by
  refine ⟨twistedConvolution α μ a k, ?_⟩
  rw [continuous_iff_continuousAt]
  intro t
  apply continuousAt_of_dominated (bound := fun g => ‖a g‖ * ‖k‖)
  · apply Eventually.of_forall
    intro s
    exact a.integrable.aestronglyMeasurable.mul ((α.continuous_uncurry.comp
      (continuous_id.prodMk (k.continuous.comp (continuous_inv.mul continuous_const))))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro s
    apply ae_of_all
    intro g
    change ‖a g * α g (k (g⁻¹ * s))‖ ≤ ‖a g‖ * ‖k‖
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((α.norm_apply _ _).trans_le (k.norm_coe_le_norm _)) (norm_nonneg _))
  · exact a.integrable.norm.mul_const _
  · apply ae_of_all
    intro g
    exact (continuous_const.mul ((α.continuous g).comp
      (k.continuous.comp (continuous_const.mul continuous_id)))).continuousAt

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
omit [CompleteSpace A] in
@[simp] theorem compactHaarClass_mul_left (a : HaarCrossedProduct α μ) (k : C(G, A)) :
    compactHaarClass α μ (compactHaarConvolutionLeft α μ a k) = a * compactHaarClass α μ k := by
  apply HaarCrossedProduct.ext
  exact (compactHaarClass_ae α μ _).trans ((HaarCrossedProduct.coe_mul _ _).trans
    (twistedConvolution_congr α μ EventuallyEq.rfl (compactHaarClass_ae α μ k))).symm

end Bost.LocallyCompact
