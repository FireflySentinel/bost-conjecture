module

public import Bost.LocallyCompact.HaarRowRate
public import Bost.LocallyCompact.VectorKernelSeries

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal

namespace Bost.LocallyCompact.VectorKernelSampling

variable {X D : Type*} [MeasurableSpace X] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

omit [NormedAlgebra ℝ D] in
theorem exists_degreeControlledRow (K : ℕ → VectorMeasure X D) {c n A : ℝ}
    (hc : 0 ≤ c) (hc' : 2*c ≤ 1/2) (hn : 0 < n) (hA : 0 ≤ A)
    (hK : ∀ m, (K m).variation univ ≤ ENNReal.ofReal (A*rowRate c n m)) :
    ∃ Q : VectorMeasure X D, Q.variation univ ≤ ENNReal.ofReal (A*(Real.exp (2*c*n)+2)) ∧
      ∀ E, Q E = ∑' m, K m E := by
  have hR (m : ℕ) : 0 ≤ A*rowRate c n m := by unfold rowRate; positivity
  have hs := rowRate_sum hc hc' hn
  let Q := rowSeries K (fun m => A*rowRate c n m) hR hK (hs.1.mul_left A)
  refine ⟨Q,(variation_rowSeries_le K _ hR hK (hs.1.mul_left A)).trans ?_,fun _ => rfl⟩
  rw [tsum_mul_left]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs.2 hA)

omit [NormedAlgebra ℝ D] in
theorem exists_degreeControlledTail (K : ℕ → VectorMeasure X D) {c n A : ℝ}
    (hc : 0 ≤ c) (hc' : 2*c ≤ 1/2) (hn : 0 < n) (hA : 0 ≤ A)
    (hK : ∀ m, (K m).variation univ ≤ ENNReal.ofReal (A*rowRate c n m)) (N : ℕ) (hN : n ≤ N) :
    ∃ Q : VectorMeasure X D, (∀ E, Q.variation E ≤ ENNReal.ofReal (A*(2*(1/2:ℝ)^N))) ∧
      ∀ E, Q E = ∑' m, K (N+m) E := by
  have hs : Summable (fun m => rowRate c n (N+m)) := by
    simpa only [Nat.add_comm N] using ((summable_nat_add_iff N).mpr (rowRate_sum hc hc' hn).1)
  have hR (m : ℕ) : 0 ≤ A*rowRate c n (N+m) := by unfold rowRate; positivity
  let Q := rowSeries (fun m => K (N+m)) (fun m => A*rowRate c n (N+m)) hR
    (fun m => hK (N+m)) (hs.mul_left A)
  refine ⟨Q,fun E => (measure_mono (subset_univ E)).trans
    ((variation_rowSeries_le _ _ hR (fun m => hK (N+m)) (hs.mul_left A)).trans ?_),fun _ => rfl⟩
  rw [tsum_mul_left]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (rowRate_tail hc hc' hn N hN) hA)

end Bost.LocallyCompact.VectorKernelSampling
