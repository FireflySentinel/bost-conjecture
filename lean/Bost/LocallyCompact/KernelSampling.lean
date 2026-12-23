module

public import Bost.Ell1
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section
open scoped Matrix.Norms.Operator
open MeasureTheory Filter

namespace Bost.LocallyCompact.KernelSampling

variable {ι X D : Type*} [Fintype ι] [MeasurableSpace X]
  [NormedRing D] [NormedSpace ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]

def sample (μ : ι → ι → Measure X) (f : ι → ι → X → D) : Matrix ι ι D :=
  Matrix.of fun i j => ∫ x, f i j x ∂μ i j

def sampleComposition (μ : ι → ι → Measure X) (f : ι → ι → X → D)
    (v : X → ι → D) : Matrix ι ι D :=
  Matrix.of fun i k => ∑ j, ∫ x, f i j x * v x k ∂μ i j

theorem norm_sampleComposition_sub (μ : ι → ι → Measure X) (f : ι → ι → X → D)
    (v : X → ι → D) (V : Matrix ι ι D) (hf : ∀ i j, Integrable (f i j) (μ i j))
    (hv : ∀ i j k, AEStronglyMeasurable (fun x => v x k) (μ i j))
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (mass : ∀ i, (∑ j, ∫ x, ‖f i j x‖ ∂μ i j) ≤ M)
    (oscillation : ∀ i j, ∀ᵐ x ∂μ i j, ∑ k, ‖v x k - V j k‖ ≤ δ) :
    ‖sampleComposition μ f v - sample μ f * V‖ ≤ M * δ := by
  have hdiff (i j k : ι) : Integrable (fun x => f i j x * (v x k - V j k)) (μ i j) := by
    refine ((hf i j).norm.mul_const δ).mono' ((hf i j).1.mul ((hv i j k).sub aestronglyMeasurable_const)) ?_
    filter_upwards [oscillation i j] with x hx
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (?_ : ‖v x k - V j k‖ ≤ δ) (norm_nonneg _))
    exact (Finset.single_le_sum (fun b _ => norm_nonneg (v x b - V j b)) (Finset.mem_univ k)).trans hx
  have hprod (i j k : ι) : Integrable (fun x => f i j x * v x k) (μ i j) := by
    convert (hdiff i j k).add ((hf i j).mul_const (V j k)) using 1
    funext x
    simp [mul_sub]
  have hentry (i k : ι) :
      (sampleComposition μ f v - sample μ f * V) i k =
        ∑ j, ∫ x, f i j x * (v x k - V j k) ∂μ i j := by
    simp only [sampleComposition, sample, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← integral_mul_const_of_integrable (hf i j), ← integral_sub (hprod i j k) ((hf i j).mul_const _)]
    exact integral_congr_ae (ae_of_all _ fun x => (mul_sub _ _ _).symm)
  have hsum (i j : ι) :
      (∑ k, ∫ x, ‖f i j x * (v x k - V j k)‖ ∂μ i j) ≤ δ * ∫ x, ‖f i j x‖ ∂μ i j := by
    rw [← integral_finsetSum _ (fun k _ => (hdiff i j k).norm), ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ (fun k _ => (hdiff i j k).norm))
      ((hf i j).norm.const_mul δ) ?_
    filter_upwards [oscillation i j] with x hx
    calc
      _ ≤ ∑ k, ‖f i j x‖ * ‖v x k - V j k‖ := Finset.sum_le_sum fun k _ => norm_mul_le _ _
      _ = ‖f i j x‖ * ∑ k, ‖v x k - V j k‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ δ * ‖f i j x‖ := by rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  refine Ell1.matrix_norm_le (mul_nonneg hM hδ) fun i => ?_
  simp only [hentry]
  calc
    _ ≤ ∑ k, ∑ j, ‖∫ x, f i j x * (v x k - V j k) ∂μ i j‖ :=
      Finset.sum_le_sum fun k _ => norm_sum_le _ _
    _ ≤ ∑ k, ∑ j, ∫ x, ‖f i j x * (v x k - V j k)‖ ∂μ i j :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => norm_integral_le_integral_norm _
    _ = ∑ j, ∑ k, ∫ x, ‖f i j x * (v x k - V j k)‖ ∂μ i j := Finset.sum_comm
    _ ≤ ∑ j, δ * ∫ x, ‖f i j x‖ ∂μ i j := Finset.sum_le_sum fun j _ => hsum i j
    _ ≤ M * δ := by rw [← Finset.mul_sum, mul_comm M]; exact mul_le_mul_of_nonneg_left (mass i) hδ

end Bost.LocallyCompact.KernelSampling
