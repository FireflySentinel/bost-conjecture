module

public import Bost.LocallyCompact.KernelSampling
public import Mathlib.MeasureTheory.VectorMeasure.Integral

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.VectorMeasure
open scoped Matrix.Norms.Operator

namespace Bost.LocallyCompact.VectorKernelSampling

variable {ι X D : Type*} [Fintype ι] [MeasurableSpace X]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

def rowMul : D →L[ℝ] D →L[ℝ] D := (ContinuousLinearMap.mul ℝ D).flip

omit [CompleteSpace D] in
theorem norm_rowMul_le : ‖rowMul (D := D)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro b
  exact (norm_mul_le b a).trans_eq (mul_comm ‖b‖ ‖a‖)

def sampleComposition (μ : ι → ι → VectorMeasure X D) (v : X → ι → D) : Matrix ι ι D :=
  Matrix.of fun i k => ∑ j, ∫ᵛ x, v x k ∂[rowMul; μ i j]

def sample (μ : ι → ι → VectorMeasure X D) : Matrix ι ι D :=
  Matrix.of fun i j => μ i j univ

theorem norm_sampleComposition_sub (μ : ι → ι → VectorMeasure X D)
    (v : X → ι → D) (V : Matrix ι ι D) (hfinite : ∀ i j, IsFiniteMeasure (μ i j).variation)
    (hv : ∀ i j k, (μ i j).Integrable (fun x => v x k))
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (mass : ∀ i, (∑ j, ((μ i j).variation univ).toReal) ≤ M)
    (oscillation : ∀ i j, ∀ᵐ x ∂(μ i j).variation, ∑ k, ‖v x k - V j k‖ ≤ δ) :
    ‖sampleComposition μ v - sample μ * V‖ ≤ M * δ := by
  have hdiff (i j k : ι) : (μ i j).Integrable (fun x => v x k - V j k) := by
    let := hfinite i j
    exact (hv i j k).sub (integrable_const _)
  have hentry (i k : ι) :
      (sampleComposition μ v - sample μ * V) i k =
        ∑ j, ∫ᵛ x, v x k - V j k ∂[rowMul; μ i j] := by
    simp only [sampleComposition, sample, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    let := hfinite i j
    have hb : (μ i j).Integrable (fun _ => V j k) := integrable_const _
    have he := VectorMeasure.integral_sub (B := rowMul) (hv i j k) hb
    simp only [Pi.sub_apply] at he
    rw [he, VectorMeasure.integral_const]
    rfl
  have hnorm (i j k : ι) :
      ‖∫ᵛ x, v x k - V j k ∂[rowMul; μ i j]‖ ≤
        ∫ x, ‖v x k - V j k‖ ∂(μ i j).variation := by
    refine (norm_integral_le_integral_norm (B := rowMul) (μ := μ i j)
      (f := fun x => v x k - V j k)).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_rowMul_le (D := D))
      (integral_nonneg (μ := (μ i j).variation) (f := fun x => ‖v x k - V j k‖)
        fun _ => norm_nonneg _)
  have hsum (i j : ι) :
      (∑ k, ∫ x, ‖v x k - V j k‖ ∂(μ i j).variation) ≤ δ * ((μ i j).variation univ).toReal := by
    let := hfinite i j
    rw [← integral_finsetSum _ (fun k _ => (hdiff i j k).norm)]
    refine (integral_mono_ae (integrable_finsetSum _ (fun k _ => (hdiff i j k).norm))
      (integrable_const δ) (oscillation i j)).trans_eq ?_
    simp [Measure.real, smul_eq_mul,mul_comm]
  refine Ell1.matrix_norm_le (mul_nonneg hM hδ) fun i => ?_
  simp only [hentry]
  calc
    _ ≤ ∑ k, ∑ j, ‖∫ᵛ x, v x k - V j k ∂[rowMul; μ i j]‖ :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ k, ∑ j, ∫ x, ‖v x k - V j k‖ ∂(μ i j).variation :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hnorm i j k
    _ = ∑ j, ∑ k, ∫ x, ‖v x k - V j k‖ ∂(μ i j).variation := Finset.sum_comm
    _ ≤ ∑ j, δ * ((μ i j).variation univ).toReal := Finset.sum_le_sum fun j _ => hsum i j
    _ ≤ M*δ := by rw [← Finset.mul_sum, mul_comm M]; exact mul_le_mul_of_nonneg_left (mass i) hδ

end Bost.LocallyCompact.VectorKernelSampling
