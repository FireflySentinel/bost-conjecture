module

public import Bost.LocallyCompact.CompactInducedCoefficients
public import Bost.LocallyCompact.HaarConvolution
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

set_option backward.isDefEq.respectTransparency false

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A]
    [IsScalarTower ℝ 𝕜 A] [StarRing A] [CStarRing A]
    {K : Subgroup G} (β : IsometricAction 𝕜 K A) [β.PreservesStar]

local notation "D" => Bost.Analytic.CompactInducedCoefficients β

def compactInducedHaarKernel (f : G → D) (x y : G) : A := (f (x * y⁻¹)).val x

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ A]
    [IsScalarTower ℝ 𝕜 A] in
theorem compactInducedHaarKernel_right (f : G → D) (x y : G) (k : K) :
    compactInducedHaarKernel β f (x * (k : G)) (y * (k : G)) = β k⁻¹ (compactInducedHaarKernel β f x y) := by
  have h : (x * (k : G)) * (y * (k : G))⁻¹ = x * y⁻¹ := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc (k : G), mul_inv_cancel, one_mul]
  rw [compactInducedHaarKernel, h]
  exact (f (x * y⁻¹)).property x k

omit [IsScalarTower ℝ 𝕜 A] in
theorem compactInducedHaarKernel_product (μ : Measure G) [IsMulLeftInvariant μ]
    (f k : G → D) (x y : G) :
    (∫ h, (f h).val x * (k (h⁻¹ * (x * y⁻¹))).val (h⁻¹ * x) ∂μ) =
      ∫ z, compactInducedHaarKernel β f x z * compactInducedHaarKernel β k z y ∂μ.inv := by
  let F (h : G) := (f h).val x * (k (h⁻¹ * (x * y⁻¹))).val (h⁻¹ * x)
  let P (z : G) := compactInducedHaarKernel β f x z * compactInducedHaarKernel β k z y
  change (∫ h, F h ∂μ) = ∫ z, P z ∂μ.inv
  calc
    _ = ∫ t, F (x * t) ∂μ := (integral_mul_left_eq_self F x).symm
    _ = ∫ t, P t⁻¹ ∂μ := integral_congr_ae (ae_of_all μ fun t => by
      have h : (x * t)⁻¹ * x = t⁻¹ := by rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      change (f (x * t)).val x * (k ((x * t)⁻¹ * (x * y⁻¹))).val ((x * t)⁻¹ * x) =
        compactInducedHaarKernel β f x t⁻¹ * compactInducedHaarKernel β k t⁻¹ y
      rw [compactInducedHaarKernel, compactInducedHaarKernel, inv_inv, ← mul_assoc, h])
    _ = _ := by
      rw [Measure.inv_def]
      exact ((MeasurableEquiv.inv G).measurableEmbedding.integral_map (μ := μ) P).symm

section Evaluation

variable [NormedSpace ℝ (Bost.Analytic.CompactInducedCoefficients β)]
    [IsScalarTower ℝ 𝕜 (Bost.Analytic.CompactInducedCoefficients β)]
    [IsScalarTower ℝ (Bost.Analytic.CompactInducedCoefficients β) (Bost.Analytic.CompactInducedCoefficients β)]
    [SMulCommClass ℝ (Bost.Analytic.CompactInducedCoefficients β) (Bost.Analytic.CompactInducedCoefficients β)]
    [CompleteSpace A]

def compactInducedKernelEvaluation (x : G) : D →L[𝕜] A :=
  ({ toFun := fun f => f.val x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : D →ₗ[𝕜] A).mkContinuous
    1 fun f => by
      rw [one_mul]
      exact (f.val.toBCF).norm_coe_le_norm x

omit [IsScalarTower ℝ 𝕜 A] in
omit [IsScalarTower ℝ 𝕜 D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] in
theorem compactInducedHaarKernel_convolution (μ : Measure G) [IsMulLeftInvariant μ]
    (f k : G → D) (x y : G)
    (hf : Integrable (fun h => f h * Bost.Analytic.compactInducedCoefficientAction β h (k (h⁻¹ * (x * y⁻¹)))) μ) :
    compactInducedHaarKernel β
      (twistedConvolution (Bost.Analytic.compactInducedCoefficientAction β) μ f k) x y =
      ∫ z, compactInducedHaarKernel β f x z * compactInducedHaarKernel β k z y ∂μ.inv := by
  change (compactInducedKernelEvaluation β x)
    (∫ h, f h * Bost.Analytic.compactInducedCoefficientAction β h (k (h⁻¹ * (x * y⁻¹))) ∂μ) = _
  let v : D →L[𝕜] A := compactInducedKernelEvaluation β x
  let F (h : G) := f h * Bost.Analytic.compactInducedCoefficientAction β h (k (h⁻¹ * (x * y⁻¹)))
  calc
    _ = v (∫ h, F h ∂μ) := rfl
    _ = ∫ h, v (F h) ∂μ := (ContinuousLinearMap.integral_comp_comm (𝕜 := 𝕜) (E := D) (Fₗ := A)
      (μ := μ) (φ := F) v hf).symm
    _ = ∫ h, (f h).val x * (k (h⁻¹ * (x * y⁻¹))).val (h⁻¹ * x) ∂μ := by
      rfl
    _ = _ := compactInducedHaarKernel_product β μ f k x y

end Evaluation
end Bost.LocallyCompact
