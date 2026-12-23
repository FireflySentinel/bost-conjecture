module

public import Bost.LocallyCompact.VectorKernelFubini
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Bost.LocallyCompact.VectorKernelSampling

variable {ι X D : Type*} [Fintype ι] [MeasurableSpace X]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

def cellSample (C : ι → Set X) (x : ι → X) (K : X → VectorMeasure X D) : Matrix ι ι D :=
  Matrix.of fun i j => K (x i) (C j)

omit [Fintype ι] [NormedAlgebra ℝ D] [CompleteSpace D] in
@[simp] theorem cellSample_sub (C : ι → Set X) (x : ι → X) (K L : X → VectorMeasure X D) :
    cellSample C x (fun y => K y-L y) = cellSample C x K-cellSample C x L := rfl

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem norm_cellSample_le (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Disjoint on C)) (x : ι → X) (K : X → VectorMeasure X D) {M : ℝ≥0}
    (hK : ∀ i, (K (x i)).variation univ ≤ M) : ‖cellSample C x K‖ ≤ (M:ℝ) := by
  refine Ell1.matrix_norm_le M.coe_nonneg fun i => ?_
  have := IsFiniteMeasure.mk ((hK i).trans_lt ENNReal.coe_lt_top)
  have hmass := sum_measureReal_le_measureReal_univ (μ := (K (x i)).variation)
    (s := Finset.univ) (fun j _ => hC j) (hdisj.set_pairwise _)
  refine (Finset.sum_le_sum (g := fun j => (K (x i)).variation.real (C j)) fun j _ => ?_).trans (hmass.trans ?_)
  · exact norm_measure_le_variation (μ := K (x i)) (E := C j)
  · simpa only [Measure.real,ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top (hK i)

theorem norm_cellSample_compose_sub_supported (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Disjoint on C)) (x : ι → X)
    (K L : X → VectorMeasure X D) {M N δ : ℝ≥0}
    (hcover : ∀ i, (K (x i)).restrict (⋃ j, C j) = K (x i))
    (hK : ∀ x, (K x).variation univ ≤ M) (hL : ∀ x, (L x).variation univ ≤ N)
    (hLm : ∀ E : Set X, MeasurableSet E → StronglyMeasurable fun x => L x E)
    (hosc : ∀ j, ∀ y ∈ C j, (L y-L (x j)).variation univ ≤ δ) :
    letI (x : X) : IsFiniteMeasure (K x).variation := ⟨(hK x).trans_lt ENNReal.coe_lt_top⟩
    ‖cellSample C x (fun y => composeRow (K y) L hL hLm) -
      cellSample C x K * cellSample C x L‖ ≤ (M:ℝ)*(δ:ℝ) := by
  let (y : X) : IsFiniteMeasure (K y).variation := ⟨(hK y).trans_lt ENNReal.coe_lt_top⟩
  let (y : X) : IsFiniteMeasure (L y).variation := ⟨(hL y).trans_lt ENNReal.coe_lt_top⟩
  let μ := fun i j => (K (x i)).restrict (C j)
  let v := fun y j => L y (C j)
  have hμ (i j : ι) : IsFiniteMeasure (μ i j).variation := inferInstanceAs
    (IsFiniteMeasure ((K (x i)).restrict (C j)).variation)
  have hnorm (y : X) (j : ι) : ‖v y j‖ ≤ N := by
    refine (norm_measure_le_variation (μ := L y)).trans ?_
    simpa only [Measure.real,ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top ((measure_mono (subset_univ (C j))).trans (hL y))
  have hint (i j : ι) : (K (x i)).Integrable (fun y => v y j) :=
    (integrable_const (N:ℝ)).mono' (hLm _ (hC j)).aestronglyMeasurable (ae_of_all _ fun y => hnorm y j)
  have hiv (i j k : ι) : (μ i j).Integrable (fun y => v y k) := by
    rw [VectorMeasure.Integrable,variation_restrict (hC j)]
    exact MeasureTheory.Integrable.integrableOn (hint i k)
  have he : cellSample C x (fun y => composeRow (K y) L hL hLm) = sampleComposition μ v := by
    ext i k
    change (∫ᵛ y, v y k ∂[rowMul; K (x i)]) = ∑ j, ∫ᵛ y, v y k ∂[rowMul; μ i j]
    have he' := VectorMeasure.setIntegral_iUnion_fintype (μ := K (x i)) (B := rowMul)
      (f := fun y => v y k) hC hdisj (fun j => by simpa only [VectorMeasure.IntegrableOn] using hiv i j k)
    change (∫ᵛ y, v y k ∂[rowMul; (K (x i)).restrict (⋃ j, C j)]) = _ at he'
    rw [hcover i] at he'
    exact he'
  have heK : cellSample C x K = sample μ := by
    ext i j
    change K (x i) (C j) = (μ i j) univ
    simp [μ]
  have hmass (i : ι) : (∑ j, ((μ i j).variation univ).toReal) ≤ (M:ℝ) := by
    have hh := sum_measureReal_le_measureReal_univ (μ := (K (x i)).variation)
      (s := Finset.univ) (fun j _ => hC j) (hdisj.set_pairwise _)
    simp only [μ,variation_restrict (hC _),Measure.restrict_apply_univ]
    exact hh.trans (by simpa only [Measure.real,ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top (hK (x i)))
  have ho (i j : ι) : ∀ᵐ y ∂(μ i j).variation, (∑ k, ‖v y k - cellSample C x L j k‖) ≤ (δ:ℝ) := by
    rw [show (μ i j).variation = (K (x i)).variation.restrict (C j) from variation_restrict (hC j)]
    refine (ae_restrict_iff' (hC j)).mpr (ae_of_all _ fun y hy => ?_)
    let Q := L y-L (x j)
    let : IsFiniteMeasure Q.variation := ⟨(hosc j y hy).trans_lt ENNReal.coe_lt_top⟩
    have hh := sum_measureReal_le_measureReal_univ (μ := Q.variation)
      (s := Finset.univ) (fun k _ => hC k) (hdisj.set_pairwise _)
    have hlast : Q.variation.real univ ≤ (δ:ℝ) := by
      simpa only [Measure.real,ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top (hosc j y hy)
    calc
      _ ≤ ∑ k, Q.variation.real (C k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact norm_measure_le_variation (μ := Q) (E := C k)
      _ ≤ _ := hh.trans hlast
  rw [he,heK]
  exact norm_sampleComposition_sub μ v (cellSample C x L) hμ hiv M.coe_nonneg δ.coe_nonneg hmass ho

theorem norm_cellSample_compose_sub (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Disjoint on C)) (hcover : (⋃ i, C i) = univ) (x : ι → X)
    (K L : X → VectorMeasure X D) {M N δ : ℝ≥0}
    (hK : ∀ x, (K x).variation univ ≤ M) (hL : ∀ x, (L x).variation univ ≤ N)
    (hLm : ∀ E : Set X, MeasurableSet E → StronglyMeasurable fun x => L x E)
    (hosc : ∀ j, ∀ y ∈ C j, (L y-L (x j)).variation univ ≤ δ) :
    letI (x : X) : IsFiniteMeasure (K x).variation := ⟨(hK x).trans_lt ENNReal.coe_lt_top⟩
    ‖cellSample C x (fun y => composeRow (K y) L hL hLm) -
      cellSample C x K * cellSample C x L‖ ≤ (M:ℝ)*(δ:ℝ) :=
  norm_cellSample_compose_sub_supported C hC hdisj x K L (fun i => by rw [hcover,VectorMeasure.restrict_univ])
    hK hL hLm hosc

end Bost.LocallyCompact.VectorKernelSampling
