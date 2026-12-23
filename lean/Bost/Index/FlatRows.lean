module

public import Bost.Index.KernelFactory
public import Bost.LocallyCompact.HaarFlatResidual

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp
open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Bost.Index

open Bost.An Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact Bost.LocallyCompact.HaarWords
  Bost.LocallyCompact.VectorKernelSampling Timeline

section Marks

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
theorem windowMarks_all_of_card (w : WindowCoordinates X) {J : Finset ℤ} (time : ℤ → ℝ)
    (hmono : StrictMonoOn (fun i : ℕ => (w.2.2 i).1) (Iio w.2.1))
    (hcard : (windowMarks J time w).card = J.card) :
    ∀ j ∈ J, ∃ i ∈ windowMarks J time w, time j = (w.2.2 i).1 := by
  classical
  let K := windowMarks J time w
  have hchoose (i : ℕ) (hi : i ∈ K) : ∃ j ∈ J, time j = (w.2.2 i).1 := by
    have ⟨_, j, hj, he⟩ := (mem_windowMarks J time w i).mp hi
    exact ⟨j, hj, he⟩
  let f : ℕ → ℤ := fun i => if hi : i ∈ K then Classical.choose (hchoose i hi) else 0
  have hf (i : ℕ) (hi : i ∈ K) : f i ∈ J ∧ time (f i) = (w.2.2 i).1 := by
    rw [show f i = Classical.choose (hchoose i hi) from dite_eq_left hi]
    exact Classical.choose_spec (hchoose i hi)
  have hinj : Set.InjOn f K := by
    intro i hi k hk h
    have hEq : (w.2.2 i).1 = (w.2.2 k).1 := by rw [← (hf i hi).2, h, (hf k hk).2]
    exact hmono.injOn ((mem_windowMarks J time w i).mp hi).1 ((mem_windowMarks J time w k).mp hk).1 hEq
  have hsub : K.image f ⊆ J := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact (hf i hi).1
  have hEq : K.image f = J := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn hinj, hcard])
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hEq.symm ▸ hj)
  exact ⟨i, hi, (hf i hi).2⟩

end Marks

section Flat

variable {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X]
  [DecidableEq X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]
  {o : X}

omit [MeasurableSingletonClass X] [IsIsometricSMul G X] in
omit [T2Space G] in
theorem rowCoefficient_odd_flat (σ : X → G) {C : Conn G} (hC : Flat C) (n ζ κ b : ℝ)
    (m : ℕ) (J : WordMark m) (y : RowIndex o) (z : WordLayerDomain G m) :
    rowCoefficient σ C .odd n ζ κ b m J (y,z) = 0 := by
  classical
  by_cases h : z ∈ LongSet m ∧ (readRow o m J.val z).val.2.card = J.val.card
  · unfold rowCoefficient
    dsimp only
    rw [ite_eq_left h]
    by_cases hT : (∑ j, (z.2 j:ℝ)) ≤ 9
    · have hwin : ∀ j ∈ J.val, kernelTimes (rowTimes y) z.2 m-kernelTimes (rowTimes y) z.2 j ≤ 1 := by
        let col := readRow o m J.val z
        have he := readRow_eq_marked o m J y z h.1
        let w := col.val.1.val
        let t : ℤ → ℝ := fun i => kernelTimes (rowTimes y) z.2 i - ∑ j, (z.2 j:ℝ)
        have hmarks : windowMarks J.val t w = col.val.2 := by
          have h₁ : w = (markedNormalizedWindow o (rowInitial y) (rowOld y) (rowTimes y) J.val z.1 z.2).1 :=
            congrArg Prod.fst he
          have h₂ : col.val.2 = (markedNormalizedWindow o (rowInitial y) (rowOld y) (rowTimes y) J.val z.1 z.2).2 :=
            congrArg Prod.snd he
          rw [h₁, h₂]
          rfl
        have hmono : StrictMonoOn (fun i : ℕ => (w.2.2 i).1) (Iio w.2.1) :=
          fun i hi j hj hij => col.val.1.property.2.1 i j hij hj
        have hcard : (windowMarks J.val t w).card = J.val.card := hmarks ▸ h.2
        intro j hj
        obtain ⟨i, hi, htime⟩ := windowMarks_all_of_card w t hmono hcard j hj
        have hir : i < w.2.1 := ((mem_windowMarks J.val t w i).mp hi).1
        have hcut := col.val.1.property.1 i hir
        change (w.2.2 i).1 ∈ Ioo (-1:ℝ) 0 at hcut
        have h₀ : kernelTimes (rowTimes y) z.2 0 = 0 := by simp [kernelTimes, Bost.An.Rows.extendT]
        have hm := kernelTimes_length (rowTimes y) z.2
        simp only [len, zero_add, h₀, sub_zero] at hm
        change kernelTimes (rowTimes y) z.2 j - (∑ j, (z.2 j:ℝ)) = (w.2.2 i).1 at htime
        rw [hm]
        linarith [hcut.1]
      rw [residualWordCoefficient_odd_flat hC (rowHistory σ y) (rowTimes y) (rowTimes_monotone y)
        (rowMarks_neg y) (Finset.mem_powerset.mp J.property) z.1 z.2 hT hwin, mul_zero]
    · have hzero := residualWordForm_zero_of_length .odd C (rowHistory σ y) (rowTimes y) z.1 z.2
        (Or.inr (lt_of_not_ge hT))
      simp [residualWordCoefficient, hzero, entry]
  · unfold rowCoefficient
    rw [ite_eq_right h]

omit [IsIsometricSMul G X] in
omit [MeasurableSingletonClass X] in
omit [T2Space G] in
theorem rowCoefficient_even_flat_nonempty (σ : X → G) {C : Conn G} (hC : Flat C) (n ζ κ b : ℝ)
    (m : ℕ) (J : WordMark m) (y : RowIndex o) (hy : y.val.2.Nonempty) (z : WordLayerDomain G m) :
    rowCoefficient σ C .even n ζ κ b m J (y,z) = 0 := by
  classical
  have hy' : (rowMarks y).Nonempty := Finset.card_pos.mp (by rw [rowMarks_card]; exact Finset.card_pos.mpr hy)
  unfold rowCoefficient
  dsimp only
  split_ifs
  · rw [residualWordCoefficient_even_flat_nonempty hC (rowHistory σ y) (rowTimes y) (rowMarks_neg y)
      hy' (Finset.mem_powerset.mp J.property) z.1 z.2, mul_zero]
  · rfl

def initialRow (o : X) : RowIndex o :=
  ⟨(⟨(baseWindow o).1, (baseWindow_good o).1⟩, (baseWindow o).2), (baseWindow_good o).2⟩

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Countable X] [DecidableEq X]
    [DiscreteTopology X] in
omit [MeasurableSingletonClass X] in
theorem initialRow_marks (o : X) : rowMarks (initialRow o) = ∅ := rfl

omit [MeasurableSpace X] [BorelSpace X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
omit [MeasurableSingletonClass X] in
theorem initialRow_variation (o : X) : coordinateVariation o (initialRow o).val.1.val = 0 := by
  simp [initialRow, baseWindow, coordinateVariation, variationBetween]

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
theorem rowMarks_eq_empty_of_empty {y : RowIndex o} (h : y.val.2 = ∅) : rowMarks y = ∅ := by
  rw [rowMarks, h, Finset.image_empty]

omit [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X] in
theorem residual_even_flat_independent (σ : X → G) {C : Conn G} (hC : Flat C) (y y' : RowIndex o)
    {m : ℕ} (J : Finset ℤ) (z : WordLayerDomain G m) :
    residualWordCoefficient .even C (rowHistory σ y) (rowTimes y) ∅ J z.1 z.2 =
      residualWordCoefficient .even C (rowHistory σ y') (rowTimes y') ∅ J z.1 z.2 := by
  have hZ (b : ℤ → G) (v : ℤ → ℝ) : C.logZ b 0 m v = 0 := by simp [Conn.logZ, Conn.theta, hC _]
  simp only [residualWordCoefficient, residualWordForm, hZ, Real.exp_zero, one_mul]
  congr 1
  refine hC.R_const _ _ _ _ _ 0 (fun i hi => ?_)
  by_cases h : i = 0
  · subst i
    simp [kernelTimes, Bost.An.Rows.extendT]
  · have h' : ¬ i ≤ 0 := by omega
    simp [kernelTimes, Bost.An.Rows.extendT, h']

omit [IsIsometricSMul G X] in
omit [MeasurableSingletonClass X] in
omit [T2Space G] in
theorem rowCoefficient_even_flat_factor (σ : X → G) {C : Conn G} (hC : Flat C) (n ζ κ b : ℝ)
    (m : ℕ) (J : WordMark m) (y : RowIndex o) (z : WordLayerDomain G m) :
    rowCoefficient σ C .even n ζ κ b m J (y,z) =
      (if y.val.2 = ∅ then Real.exp (-κ*coordinateVariation o y.val.1.val) else 0) *
        rowCoefficient σ C .even n ζ κ b m J (initialRow o,z) := by
  classical
  by_cases hy : y.val.2 = ∅
  · unfold rowCoefficient
    dsimp only
    rw [ite_eq_left hy, rowMarks_eq_empty_of_empty hy, initialRow_marks, initialRow_variation,
      residual_even_flat_independent σ hC y (initialRow o) J.val z]
    simp only [Finset.card_empty, pow_zero, div_one, sub_zero]
    split_ifs
    · rw [show κ * (coordinateVariation o (readRow o m J.val z).val.1.val - coordinateVariation o y.val.1.val) -
          b*totalLength (displacement o) (m+1) z.1 =
        (κ*coordinateVariation o (readRow o m J.val z).val.1.val - b*totalLength (displacement o) (m+1) z.1) +
          (-κ*coordinateVariation o y.val.1.val) by ring, Real.exp_add]
      ring
    · rw [mul_zero]
  · rw [ite_eq_right hy, zero_mul]
    exact rowCoefficient_even_flat_nonempty σ hC n ζ κ b m J y (Finset.nonempty_iff_ne_empty.mpr hy) z


def flatWeight (κ : ℝ) (y : RowIndex o) : ℝ :=
  if y.val.2 = ∅ then Real.exp (-κ*coordinateVariation o y.val.1.val) else 0

omit [DecidableEq X] in
omit [BorelSpace X] [DiscreteTopology X] in
theorem flatWeight_measurable (κ : ℝ) : Measurable (flatWeight κ (o := o)) := by
  unfold flatWeight
  exact Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_subtype_coe) measurable_const)
    (Real.measurable_exp.comp (measurable_rowVariation.const_mul (-κ))) measurable_const

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
theorem flatWeight_bounds {κ : ℝ} (hκ : 0 ≤ κ) (y : RowIndex o) : 0 ≤ flatWeight κ y ∧ flatWeight κ y ≤ 1 := by
  unfold flatWeight
  split_ifs
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    have hv : 0 ≤ coordinateVariation o y.val.1.val := by
      rw [coordinateVariation_row_eq]
      positivity
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) hv
  · norm_num

omit [MeasurableSpace X] [BorelSpace X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
omit [MeasurableSingletonClass X] in
theorem flatWeight_initial (κ : ℝ) : flatWeight κ (initialRow o) = 1 := by
  simp [flatWeight, initialRow, baseWindow, coordinateVariation, variationBetween]


variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  (Λ : ∀ m, VectorMeasure (WordLayerDomain G m) D)
  (σ : X → G) {C : Conn G} (hC : Flat C) {n ζ κ b : ℝ} {M : ℝ≥0}

omit [MeasurableSingletonClass X] [IsIsometricSMul G X] in
omit [T2Space G] in
include hC in
theorem odd_rows_flat (h : Admissible o Λ (rowCoefficient σ C .odd n ζ κ b) M) :
    ∀ y, h.rows.rows y = 0 := by
  intro y
  ext E hE
  rw [_root_.zero_apply]
  exact h.rows_eq_zero y fun m J z _ => rowCoefficient_odd_flat σ hC n ζ κ b m J y z

omit [IsIsometricSMul G X] in
omit [MeasurableSingletonClass X] in
omit [T2Space G] in
include hC in
theorem even_rows_flat_factor (h : Admissible o Λ (rowCoefficient σ C .even n ζ κ b) M) :
    ∀ y, h.rows.rows y = flatWeight κ y • h.rows.rows (initialRow o) := by
  intro y
  ext E hE
  rw [_root_.smul_apply, h.rows_apply, h.rows_apply, ← tsum_const_smul'']
  apply tsum_congr
  intro m
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro J _
  have hread : Measurable (fun p : RowIndex o × WordLayerDomain G m => readRow o m J.val p.2) :=
    (measurable_readRow (G := G) o m J.val).comp
    (measurable_snd : Measurable (Prod.snd : RowIndex o × WordLayerDomain G m → WordLayerDomain G m))
  have hi (y' : RowIndex o) : (Λ m).Integrable fun z => rowCoefficient σ C .even n ζ κ b m J (y', z) :=
    ⟨((h.measurable m J).comp measurable_prodMk_left).aestronglyMeasurable, (h.lintegral m J y').lt_top⟩
  rw [layer_apply hread (hi y) hE, layer_apply hread (hi (initialRow o)) hE]
  have hfun : (fun z => ((fun z => readRow o m J.val z) ⁻¹' E).indicator
      (fun z => rowCoefficient σ C .even n ζ κ b m J (y,z)) z) =
    flatWeight κ y • (fun z => ((fun z => readRow o m J.val z) ⁻¹' E).indicator
      (fun z => rowCoefficient σ C .even n ζ κ b m J (initialRow o,z)) z) := by
    funext z
    by_cases hz : readRow o m J.val z ∈ E
    · simp only [indicator_of_mem (show z ∈ (fun z => readRow o m J.val z) ⁻¹' E from hz), Pi.smul_apply,
        smul_eq_mul, flatWeight]
      exact rowCoefficient_even_flat_factor σ hC n ζ κ b m J y z
    · simp only [indicator_of_notMem (show z ∉ (fun z => readRow o m J.val z) ⁻¹' E from hz), Pi.smul_apply, smul_zero]
  rw [hfun, VectorMeasure.integral_smul]


end Flat

end Bost.Index
