module

public import Bost.LocallyCompact.VectorKernelComposition
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

noncomputable section
open Set Function MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal

namespace Bost.LocallyCompact.VectorKernelSampling

variable {X D : Type*} [MeasurableSpace X] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem variation_finite {μ : VectorMeasure X D} {C : ℝ} (h : μ.variation univ ≤ ENNReal.ofReal C) :
    IsFiniteMeasure μ.variation := ⟨h.trans_lt ENNReal.ofReal_lt_top⟩

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
private theorem norm_row_apply_le {μ : VectorMeasure X D} {C : ℝ} (hC : 0 ≤ C)
    (h : μ.variation univ ≤ ENNReal.ofReal C) (E : Set X) : ‖μ E‖ ≤ C := by
  let := variation_finite h
  refine (norm_measure_le_variation (μ := μ)).trans ?_
  have hh := (measure_mono (subset_univ E)).trans h
  simpa only [Measure.real,ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hh

def rowSeries (K : ℕ → VectorMeasure X D) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i)
    (h : ∀ i, (K i).variation univ ≤ ENNReal.ofReal (C i)) (hs : Summable C) :
    VectorMeasure X D where
  measureOf' E := ∑' i, K i E
  empty' := by simp
  not_measurable' {E} hE := by simp [VectorMeasure.not_measurable (i := E) _ hE]
  m_iUnion' E hE hdisj := by
    have hmass (i : ℕ) : ∑' j, (K i).variation.real (E j) ≤ C i := by
      let := variation_finite (h i)
      change (∑' j, ((K i).variation (E j)).toReal) ≤ _
      rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), ← measure_iUnion hdisj hE]
      have hh := (measure_mono (subset_univ (⋃ j, E j))).trans (h i)
      simpa only [ENNReal.toReal_ofReal (hC i)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    have hpartial (i : ℕ) : Summable fun j => (K i).variation.real (E j) := by
      let := variation_finite (h i)
      exact summable_measure_toReal hE hdisj
    have hnorm (i j : ℕ) : ‖K i (E j)‖ ≤ (K i).variation.real (E j) := by
      let := variation_finite (h i)
      exact norm_measure_le_variation
    have hr (i : ℕ) : Summable (fun j => ‖K i (E j)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hnorm i) (hpartial i)
    have hprodNorm : Summable fun p : ℕ × ℕ => ‖K p.1 (E p.2)‖ := by
      apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      exact ⟨hr,Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
        (fun i => ((hr i).tsum_le_tsum (hnorm i) (hpartial i)).trans (hmass i)) hs⟩
    have hprod : Summable (fun p : ℕ × ℕ => K p.1 (E p.2)) := hprodNorm.of_norm
    have hc : Summable (fun j => ∑' i, K i (E j)) := hprod.prod_symm.prod
    have hh := (Summable.tsum_comm (f := fun i j => K i (E j)) hprod).trans
      (tsum_congr fun i => ((K i).m_iUnion hE hdisj).tsum_eq)
    exact hh ▸ hc.hasSum

omit [NormedAlgebra ℝ D] in
@[simp] theorem rowSeries_apply (K : ℕ → VectorMeasure X D) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i)
    (h : ∀ i, (K i).variation univ ≤ ENNReal.ofReal (C i)) (hs : Summable C) (E : Set X) :
    rowSeries K C hC h hs E = ∑' i, K i E := rfl

omit [NormedAlgebra ℝ D] in
theorem variation_rowSeries_le (K : ℕ → VectorMeasure X D) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i)
    (h : ∀ i, (K i).variation univ ≤ ENNReal.ofReal (C i)) (hs : Summable C) :
    (rowSeries K C hC h hs).variation univ ≤ ENNReal.ofReal (∑' i, C i) := by
  classical
  by_contra! hbad
  obtain ⟨P,hP,hd,_,hparts⟩ :=
    (rowSeries K C hC h hs).exists_lt_sum_of_lt_variation MeasurableSet.univ hbad
  have hnorm (E : Set X) : Summable (fun i => ‖K i E‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_row_apply_le (hC i) (h i) E) hs
  have hpartition (i : ℕ) : (∑ E ∈ P, ‖K i E‖) ≤ C i := by
    have hh := ((K i).le_variation MeasurableSet.univ hP hd).trans (h i)
    simpa only [← ofReal_norm, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (hC i)] using hh
  have hsum (Q : Finset (Set X)) : Summable (fun i => ∑ E ∈ Q, ‖K i E‖) := by
    induction Q using Finset.induction_on with
    | empty => simp
    | insert E Q hE ih =>
      simpa only [Finset.sum_insert hE] using (hnorm E).add ih
  have hshort : (∑ E ∈ P, ‖rowSeries K C hC h hs E‖) ≤ ∑' i, C i := calc
    _ ≤ ∑ E ∈ P, ∑' i, ‖K i E‖ := Finset.sum_le_sum fun E _ => norm_tsum_le_tsum_norm (hnorm E)
    _ = ∑' i, ∑ E ∈ P, ‖K i E‖ :=
      (Summable.tsum_finsetSum (fun E _ => hnorm E)).symm
    _ ≤ ∑' i, C i :=
      (hsum P).tsum_le_tsum hpartition hs
  have hshort' := ENNReal.ofReal_le_ofReal hshort
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at hshort'
  simp only [ofReal_norm] at hshort'
  exact (not_lt_of_ge hshort') hparts

omit [NormedAlgebra ℝ D] in
theorem variation_rowSeries_sub_le (K L : ℕ → VectorMeasure X D) (C B : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) (hB : ∀ i, 0 ≤ B i)
    (hK : ∀ i, (K i).variation univ ≤ ENNReal.ofReal (C i))
    (hL : ∀ i, (L i).variation univ ≤ ENNReal.ofReal (C i))
    (hKL : ∀ i, (K i-L i).variation univ ≤ ENNReal.ofReal (B i))
    (hs : Summable C) (hb : Summable B) :
    (rowSeries K C hC hK hs-rowSeries L C hC hL hs).variation univ ≤
      ENNReal.ofReal (∑' i, B i) := by
  have hEq : rowSeries K C hC hK hs-rowSeries L C hC hL hs =
      rowSeries (fun i => K i-L i) B hB hKL hb := by
    ext E hE
    have h₁ := hs.of_norm_bounded (fun i => norm_row_apply_le (hC i) (hK i) E)
    have h₂ := hs.of_norm_bounded (fun i => norm_row_apply_le (hC i) (hL i) E)
    simp only [_root_.sub_apply,rowSeries_apply]
    exact (h₁.tsum_sub h₂).symm
  rw [hEq]
  exact variation_rowSeries_le _ B hB hKL hb

end Bost.LocallyCompact.VectorKernelSampling
