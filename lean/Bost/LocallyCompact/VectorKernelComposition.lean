module

public import Bost.LocallyCompact.VectorKernelSampling
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal

namespace Bost.LocallyCompact.VectorKernelSampling

variable {X Y D : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

def composeRow (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (K : X → VectorMeasure Y D) {M : ℝ≥0}
    (hM : ∀ x, (K x).variation univ ≤ M)
    (hK : ∀ E : Set Y, MeasurableSet E → StronglyMeasurable fun x => K x E) :
    VectorMeasure Y D where
  measureOf' E := ∫ᵛ x, K x E ∂[rowMul; μ]
  empty' := by simp
  not_measurable' {E} hE := by simp [VectorMeasure.not_measurable (i := E) _ hE]
  m_iUnion' E hE hdisj := by
    have hfin (x : X) : IsFiniteMeasure (K x).variation :=
      ⟨(hM x).trans_lt ENNReal.coe_lt_top⟩
    have hbound (x : X) (i : ℕ) : ‖K x (E i)‖ ≤ (K x).variation.real (E i) := by
      let := hfin x
      exact norm_measure_le_variation
    have hsum (x : X) : Summable (fun i => (K x).variation.real (E i)) := by
      let := hfin x
      exact summable_measure_toReal hE hdisj
    have hnorm (x : X) : Summable (fun i => ‖K x (E i)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hbound x) (hsum x)
    have htotal (x : X) : (∑' i, ‖K x (E i)‖) ≤ M := by
      let := hfin x
      refine ((hnorm x).tsum_le_tsum (hbound x) (hsum x)).trans ?_
      change (∑' i, ((K x).variation (E i)).toReal) ≤ _
      rw [← ENNReal.tsum_toReal_eq (fun i => measure_ne_top _ _), ← measure_iUnion hdisj hE]
      have hh := (measure_mono (subset_univ (⋃ i, E i))).trans (hM x)
      simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hh
    apply VectorMeasure.hasSum_integral_of_dominated_convergence (fun i x => ‖K x (E i)‖)
    · exact fun i => (hK (E i) (hE i)).aestronglyMeasurable
    · exact fun _ => Eventually.of_forall fun _ => le_rfl
    · exact Eventually.of_forall hnorm
    · have hm : Measurable fun x => ∑' i, ‖K x (E i)‖ :=
        Measurable.tsum fun i => (hK (E i) (hE i)).norm.measurable
      refine (integrable_const (M : ℝ)).mono' hm.aestronglyMeasurable ?_
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
        exact htotal x
    · exact Eventually.of_forall fun x => (K x).m_iUnion hE hdisj

omit [CompleteSpace D] in
@[simp] theorem composeRow_apply (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (K : X → VectorMeasure Y D) {M : ℝ≥0}
    (hM : ∀ x, (K x).variation univ ≤ M)
    (hK : ∀ E : Set Y, MeasurableSet E → StronglyMeasurable fun x => K x E) (E : Set Y) :
    composeRow μ K hM hK E = ∫ᵛ x, K x E ∂[rowMul; μ] := rfl

omit [CompleteSpace D] in
theorem variation_composeRow_le (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (K : X → VectorMeasure Y D) {M : ℝ≥0}
    (hM : ∀ x, (K x).variation univ ≤ M)
    (hK : ∀ E : Set Y, MeasurableSet E → StronglyMeasurable fun x => K x E) :
    (composeRow μ K hM hK).variation univ ≤ M * μ.variation univ := by
  classical
  by_contra! h
  obtain ⟨P, hP, hd, hmeas, hP'⟩ :=
    (composeRow μ K hM hK).exists_lt_sum_of_lt_variation MeasurableSet.univ h
  have hnorm : ‖rowMul (D := D)‖ₑ ≤ 1 := by
    simpa only [enorm_eq_nnnorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      coe_nnnorm, NNReal.coe_one] using (norm_rowMul_le (D := D))
  have hterm (E : Set Y) (hE : E ∈ P) :
      ‖composeRow μ K hM hK E‖ₑ ≤ ∫⁻ x, ‖K x E‖ₑ ∂μ.variation := by
    rw [composeRow_apply]
    refine enorm_integral_le_lintegral_enorm.trans ?_
    simpa only [one_mul] using mul_le_mul' hnorm (le_refl (∫⁻ x, ‖K x E‖ₑ ∂μ.variation))
  have hsum : (∑ E ∈ P, ‖composeRow μ K hM hK E‖ₑ) ≤ M * μ.variation univ := calc
    _ ≤ ∑ E ∈ P, ∫⁻ x, ‖K x E‖ₑ ∂μ.variation := Finset.sum_le_sum hterm
    _ = ∫⁻ x, ∑ E ∈ P, ‖K x E‖ₑ ∂μ.variation := by
      apply (lintegral_finsetSum P _).symm
      intro E hE
      simpa only [ofReal_norm] using (hK E (hmeas E hE)).norm.measurable.ennreal_ofReal
    _ ≤ ∫⁻ _ : X, (M : ℝ≥0∞) ∂μ.variation :=
      lintegral_mono fun x => ((K x).le_variation MeasurableSet.univ hP hd).trans (hM x)
    _ = _ := lintegral_const _
  exact (not_lt_of_ge hsum) hP'

end Bost.LocallyCompact.VectorKernelSampling
