module

public import Bost.LocallyCompact.VectorKernelFubini
public import Bost.LocallyCompact.VectorKernelSeries
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal Topology

namespace Bost.LocallyCompact.VectorKernelSampling

variable {X D : Type*} [MeasurableSpace X]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

theorem integral_rowSeries (K : ℕ → VectorMeasure X D) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i)
    (h : ∀ i, (K i).variation univ ≤ ENNReal.ofReal (C i)) (hs : Summable C)
    (f : X → D) (hf : StronglyMeasurable f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖f x‖ ≤ M) :
    (∫ᵛ x, f x ∂[rowMul; rowSeries K C hC h hs]) = ∑' i, ∫ᵛ x, f x ∂[rowMul; K i] := by
  classical
  let Q := rowSeries K C hC h hs
  let F := hf.approxBounded M
  let (i : ℕ) : IsFiniteMeasure (K i).variation := ⟨(h i).trans_lt ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure Q.variation :=
    ⟨(variation_rowSeries_le K C hC h hs).trans_lt ENNReal.ofReal_lt_top⟩
  have hvar (i : ℕ) : (K i).variation.real univ ≤ C i := by
    simpa only [Measure.real,ENNReal.toReal_ofReal (hC i)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (h i)
  have hvalue (s : Set X) (i : ℕ) : ‖K i s‖ ≤ C i :=
    (norm_measure_le_variation (μ := K i)).trans
      ((measureReal_mono (subset_univ s)).trans (hvar i))
  have hsimple (n : ℕ) : (∫ᵛ x, F n x ∂[rowMul; Q]) =
      ∑' i, ∫ᵛ x, F n x ∂[rowMul; K i] := by
    simp_rw [integral_row_simple]
    have hsum (a : D) : Summable fun i => K i ((F n) ⁻¹' {a}) :=
      hs.of_norm_bounded (hvalue _)
    rw [Summable.tsum_finsetSum (fun a _ => (hsum a).mul_right a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hsum a).tsum_mul_right]
    rfl
  have hlim (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation] :
      Tendsto (fun n => ∫ᵛ x, F n x ∂[rowMul; μ]) atTop (𝓝 (∫ᵛ x, f x ∂[rowMul; μ])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (F n).stronglyMeasurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hf.norm_approxBounded_le hM n))
      (ae_of_all _ fun x => hf.tendsto_approxBounded_of_norm_le (hb x))
  have hd (n i : ℕ) : ‖∫ᵛ x, F n x ∂[rowMul; K i]‖ ≤ M*C i := by
    have h₁ := VectorMeasure.norm_integral_le_of_norm_le_const (μ := K i) (B := rowMul) (f := F n)
      (ae_of_all _ (hf.norm_approxBounded_le hM n))
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left (norm_rowMul_le (D := D)) hM) (hvar i)
      (by positivity : 0 ≤ (K i).variation.real univ) (by positivity : 0 ≤ M*1)
    exact h₁.trans (by simpa only [mul_one] using h₂)
  apply tendsto_nhds_unique (hlim Q)
  simpa only [← hsimple] using tendsto_tsum_of_dominated_convergence (hs.mul_left M)
    (fun i => hlim (K i)) (Eventually.of_forall hd)

end Bost.LocallyCompact.VectorKernelSampling
