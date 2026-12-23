module

public import Bost.Index.KernelFactory
public import Bost.Bounds.Locality

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp
open ContinuousLinearMap (lsmul)
open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Bost.Index

open Bost.An Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact Bost.LocallyCompact.HaarWords Bost.Bounds
  Bost.Analytic Bost.LocallyCompact.VectorKernelSampling Timeline

variable {G X : Type*} {A : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X]
  [DecidableEq X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ]
  [IsMulLeftInvariant μ] {d : ℕ}

local notation "B" => BanachUnitization ℂ (HaarCrossedProduct α μ)
local notation "D" => Matrix (Fin d) (Fin d) B
local instance kernelComparisonRealAlgebra : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ _

def rowEmbed {o : X} (y : RowIndex o) : MarkedWindow X := (y.val.1.val, y.val.2)

omit [DecidableEq X] in
omit [MetricSpace X] [BorelSpace X] [DiscreteTopology X] in
theorem measurableEmbedding_rowEmbed (o : X) : MeasurableEmbedding (rowEmbed (o := o)) :=
  ((MeasurableEmbedding.subtype_coe (measurableSet_reducedWindow o)).prodMap MeasurableEmbedding.id).comp
    (MeasurableEmbedding.subtype_coe (measurableSet_row o))

omit [T2Space G] [MeasurableSingletonClass X] [IsIsometricSMul G X] in
theorem coefficient_eq_marked_of_positive {o : X} (σ : X → G) (C : Conn G) (kind : ResidualKind)
    (n ζ κ b : ℝ) (m : ℕ) (J : WordMark m) (y : RowIndex o) (z : WordLayerDomain G m)
    (hpos : ∀ j, (0:ℝ) < z.2 j) :
    rowCoefficient σ C kind n ζ κ b m J (y,z)*Real.exp (b*totalLength (displacement o) (m+1) z.1) =
      markedCoefficient σ C kind n ζ κ m J y z ∧
    (rowCoefficient σ C kind n ζ κ b m J (y,z)*Real.exp (b*totalLength (displacement o) (m+1) z.1) ≠ 0 →
      rowEmbed (readRow o m J.val z) = markedRead y J z) := by
  classical
  by_cases hT : 1 ≤ ∑ i, (z.2 i : ℝ)
  · have hLong : z ∈ LongSet m := ⟨hT,hpos⟩
    have he : rowEmbed (readRow o m J.val z) = markedRead y J z := readRow_eq_marked o m J y z hLong
    refine ⟨?_, fun _ => he⟩
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    simp only [rowEmbed] at h₁ h₂
    unfold rowCoefficient markedCoefficient
    dsimp only
    rw [h₁, h₂]
    by_cases hc : (markedRead y J z).2.card = J.val.card
    · rw [ite_eq_left ⟨hLong,hc⟩, ite_eq_left hc, Real.exp_sub]
      let e := Real.exp (b * totalLength (displacement o) (m + 1) z.1)
      let q := (ζ * n) ^ J.val.card / (ζ * n) ^ (rowMarks y).card
      let V := Real.exp (κ * (coordinateVariation o (markedRead y J z).1 - coordinateVariation o y.val.1.val))
      let r := residualWordCoefficient kind C (rowHistory σ y) (rowTimes y) (rowMarks y) J.val z.1 z.2
      change q * (V / e) * r * e = q * V * r
      rw [← mul_div_assoc q V e, div_mul_eq_mul_div₀ (q * V) r e, div_mul_cancel₀ _ (Real.exp_ne_zero _)]
    · rw [ite_eq_right (fun h' => hc h'.2), ite_eq_right hc, zero_mul, zero_mul]
  · have hLong : z ∉ LongSet m := fun h => hT h.1
    have hz := residualWordForm_zero_of_length kind C (rowHistory σ y) (rowTimes y) z.1 z.2
      (Or.inl (lt_trans (lt_of_not_ge hT) (by norm_num)))
    have hz' : residualWordCoefficient kind C (rowHistory σ y) (rowTimes y) (rowMarks y) J.val z.1 z.2 = 0 :=
      by simp [residualWordCoefficient, hz, entry]
    simp only [rowCoefficient, hLong, false_and, ite_false, zero_mul, markedCoefficient, hz', mul_zero, ne_eq, not_true_eq_false, false_implies, and_self]

omit [IsIsometricSMul G X] in
theorem layer_eq_marked {o : X} (p : D) {b : ℝ}
    (hp : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    (σ : X → G) (C : Conn G) (hC : C.RespectsCosetLabels o) (kind : ResidualKind)
    (n ζ κ : ℝ) (m : ℕ) (J : WordMark m) (y : RowIndex o) {K : ℝ}
    (hK : ∀ z, |rowCoefficient σ C kind n ζ κ b m J (y,z)| ≤ K)
    {Q : RowMeasure (MarkedWindow X) D}
    (hQ : RepresentsMatrixLayer α p m 9 (markedCoefficient σ C kind n ζ κ m J y)
      (markedRead y J) Q) :
    (layer (baseLayer α o p b hp m) (rowCoefficient σ C kind n ζ κ b m J)
      (fun p => readRow o m J.val p.2) y).map rowEmbed = Q := by
  have hread : Measurable (fun z : WordLayerDomain G m => rowEmbed (readRow o m J.val z)) :=
    (measurableEmbedding_rowEmbed o).measurable.comp (measurable_readRow o m J.val)
  have hread' : Measurable (markedRead (G := G) y J) :=
    measurable_markedNormalizedWindow o (rowInitial y) (rowOld y) (rowTimes y) J.val
  let k := rowCoefficient (o := o) σ C kind n ζ κ b m J
  let P := ((baseLayer α o p b hp m).withDensity (fun z => k (y,z)) (lsmul ℝ ℝ)).map
    (fun z => rowEmbed (readRow o m J.val z))
  have hP : RepresentsMatrixLayer α p m 9
      (fun z => k (y,z)*Real.exp (b*totalLength (displacement o) (m+1) z.1))
      (fun z => rowEmbed (readRow o m J.val z)) P :=
    represents_layer α o p b hp m (by simpa only [Function.comp_def, k] using
      (measurable_rowCoefficient σ C hC kind n ζ κ b J).comp (measurable_prodMk_left (x := y))) hK hread
  have he : P = Q := by
    apply representsMatrixLayer_eq_of_ae α hread hread' hP hQ
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_durationMeasure_positive m 9)] with z hz
      exact coefficient_eq_marked_of_positive σ C kind n ζ κ b m J y z hz
    · filter_upwards [ae_durationMeasure_positive m 9] with t ht
      exact coefficient_eq_marked_of_positive σ C kind n ζ κ b m J y ((fun _ => HaarLabel.star),t) ht
  rw [← he]
  ext1 E hE
  rw [map_apply _ (measurableEmbedding_rowEmbed o).measurable hE]
  unfold layer P
  rw [map_apply _ (measurable_readRow o m J.val) ((measurableEmbedding_rowEmbed o).measurable hE),
    map_apply _ hread hE]
  rfl

omit [IsIsometricSMul G X] in
theorem rows_eq_marked {o : X} (p : D) {b : ℝ}
    (hp : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    (σ : X → G) (C : Conn G) (hC : C.RespectsCosetLabels o) (kind : ResidualKind)
    (n ζ κ : ℝ) {M : ℝ≥0}
    (hA : Admissible o (baseLayer α o p b hp) (rowCoefficient σ C kind n ζ κ b) M)
    (y : RowIndex o) (K : ℕ → ℝ)
    (hK : ∀ m J z, |rowCoefficient σ C kind n ζ κ b m J (y,z)| ≤ K m)
    (Q : RowMeasure (MarkedWindow X) D) (P : (m : ℕ) → WordMark m → RowMeasure (MarkedWindow X) D)
    (hP : ∀ m J, RepresentsMatrixLayer α p m 9 (markedCoefficient σ C kind n ζ κ m J y)
      (markedRead y J) (P m J))
    (hQ : ∀ E, Q E = ∑' m, (∑ J, P m J) E) :
    (hA.rows.rows y).map rowEmbed = Q := by
  ext1 E hE
  rw [map_apply _ (measurableEmbedding_rowEmbed o).measurable hE, hA.rows_apply]
  refine Eq.trans ?_ (hQ E).symm
  apply tsum_congr
  intro m
  simp only [FunLike.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro J _
  have he := layer_eq_marked α p hp σ C hC kind n ζ κ m J y (hK m J) (hP m J)
  rw [← he, map_apply _ (measurableEmbedding_rowEmbed o).measurable hE]

omit [IsIsometricSMul G X] in
theorem layer_eq_marked_masked {o : X} (p : D) {b : ℝ}
    (hp : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    (σ : X → G) (C : Conn G) (hC : C.RespectsCosetLabels o) (kind : ResidualKind)
    (n ζ κ : ℝ) (m : ℕ) (J : WordMark m) (y : RowIndex o) {K : ℝ}
    (hK : ∀ z, |rowCoefficient σ C kind n ζ κ b m J (y,z)| ≤ K)
    (H : (m : ℕ) → WordMark m → Set (WordLayerDomain G m)) (hH : ∀ m J, MeasurableSet (H m J))
    {Q : RowMeasure (MarkedWindow X) D}
    (hQ : RepresentsMatrixLayer α p m 9 ((H m J).indicator (markedCoefficient σ C kind n ζ κ m J y))
      (markedRead y J) Q) :
    (layer (baseLayer α o p b hp m) (maskCoefficient (rowCoefficient σ C kind n ζ κ b) H m J)
      (fun p => readRow o m J.val p.2) y).map rowEmbed = Q := by
  have hread : Measurable (fun z : WordLayerDomain G m => rowEmbed (readRow o m J.val z)) :=
    (measurableEmbedding_rowEmbed o).measurable.comp (measurable_readRow o m J.val)
  have hread' : Measurable (markedRead (G := G) y J) :=
    measurable_markedNormalizedWindow o (rowInitial y) (rowOld y) (rowTimes y) J.val
  let k := maskCoefficient (rowCoefficient (o := o) σ C kind n ζ κ b) H m J
  have hkm : Measurable k := (measurable_rowCoefficient σ C hC kind n ζ κ b J).indicator (measurable_snd (hH m J))
  have hKm z : |k (y,z)| ≤ K := by
    by_cases hz : z ∈ H m J
    · simpa [k, maskCoefficient, hz] using hK z
    · simp [k, maskCoefficient, hz]
      exact (abs_nonneg _).trans (hK z)
  let P := ((baseLayer α o p b hp m).withDensity (fun z => k (y,z)) (lsmul ℝ ℝ)).map
    (fun z => rowEmbed (readRow o m J.val z))
  have hP : RepresentsMatrixLayer α p m 9
      (fun z => k (y,z)*Real.exp (b*totalLength (displacement o) (m+1) z.1))
      (fun z => rowEmbed (readRow o m J.val z)) P :=
    represents_layer α o p b hp m (hkm.comp (measurable_prodMk_left (x := y))) hKm hread
  have he : P = Q := by
    apply representsMatrixLayer_eq_of_ae α hread hread' hP hQ
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_durationMeasure_positive m 9)] with z hz
      by_cases h : z ∈ H m J
      · simpa [k,maskCoefficient,h] using coefficient_eq_marked_of_positive σ C kind n ζ κ b m J y z hz
      · simp [k,maskCoefficient,h]
    · filter_upwards [ae_durationMeasure_positive m 9] with t ht
      by_cases h : ((fun _ => HaarLabel.star),t) ∈ H m J
      · simpa [k,maskCoefficient,h] using coefficient_eq_marked_of_positive σ C kind n ζ κ b m J y ((fun _ => HaarLabel.star),t) ht
      · simp [k,maskCoefficient,h]
  rw [← he]
  ext1 E hE
  rw [map_apply _ (measurableEmbedding_rowEmbed o).measurable hE]
  unfold layer P
  rw [map_apply _ (measurable_readRow o m J.val) ((measurableEmbedding_rowEmbed o).measurable hE),
    map_apply _ hread hE]
  rfl

omit [IsIsometricSMul G X] in
theorem rows_eq_marked_masked {o : X} (p : D) {b : ℝ}
    (hp : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    (σ : X → G) (C : Conn G) (hC : C.RespectsCosetLabels o) (kind : ResidualKind)
    (n ζ κ : ℝ) {M : ℝ≥0}
    (H : (m : ℕ) → WordMark m → Set (WordLayerDomain G m)) (hH : ∀ m J, MeasurableSet (H m J))
    (hA : Admissible o (baseLayer α o p b hp) (maskCoefficient (rowCoefficient σ C kind n ζ κ b) H) M)
    (y : RowIndex o) (K : ℕ → ℝ)
    (hK : ∀ m J z, |rowCoefficient σ C kind n ζ κ b m J (y,z)| ≤ K m)
    (Q : RowMeasure (MarkedWindow X) D) (P : (m : ℕ) → WordMark m → RowMeasure (MarkedWindow X) D)
    (hP : ∀ m J, RepresentsMatrixLayer α p m 9 ((H m J).indicator (markedCoefficient σ C kind n ζ κ m J y))
      (markedRead y J) (P m J))
    (hQ : ∀ E, Q E = ∑' m, (∑ J, P m J) E) :
    (hA.rows.rows y).map rowEmbed = Q := by
  ext1 E hE
  rw [map_apply _ (measurableEmbedding_rowEmbed o).measurable hE, hA.rows_apply]
  refine Eq.trans ?_ (hQ E).symm
  apply tsum_congr
  intro m
  simp only [FunLike.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro J _
  have he := layer_eq_marked_masked α p hp σ C hC kind n ζ κ m J y (hK m J) H hH (hP m J)
  rw [← he, map_apply _ (measurableEmbedding_rowEmbed o).measurable hE]

def retainedRows (o : X) (n : ℕ) : Set (RowIndex o) :=
  {y | rowLength y ≤ n^2 ∧ coordinateVariation o y.val.1.val ≤ (n:ℝ)^2}

omit [BorelSpace X] [DiscreteTopology X] [DecidableEq X] in
theorem measurableSet_retainedRows (o : X) (n : ℕ) : MeasurableSet (retainedRows o n) :=
  (measurableSet_le measurable_rowLength measurable_const).inter
    (measurableSet_le measurable_rowVariation measurable_const)

omit [DecidableEq X] in
omit [BorelSpace X] [DiscreteTopology X] in
omit [T2Space G] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X] in
theorem retainedRows_tail_of_marked {o : X} {n : ℕ} {M : ℝ≥0}
    (R : BoundedRows (RowIndex o) D M) (y : RowIndex o)
    (Q : RowMeasure (MarkedWindow X) D) (he : (R.rows y).map rowEmbed = Q) {b : ℝ}
    (hQ : Q.variation {x : MarkedWindow X | n^2 < x.1.2.1 ∨ (n:ℝ)^2 < coordinateVariation o x.1} ≤
      ENNReal.ofReal b) : (R.rows y).variation (retainedRows o n)ᶜ ≤ ENNReal.ofReal b := by
  let E : Set (MarkedWindow X) := {x | n^2 < x.1.2.1 ∨ (n:ℝ)^2 < coordinateVariation o x.1}
  have hE : MeasurableSet E := (measurableSet_lt measurable_const measurable_fst.snd.fst).union
    (measurableSet_lt measurable_const ((Timeline.measurable_coordinateVariation o).comp measurable_fst))
  have hpre : rowEmbed (o := o) ⁻¹' E = (retainedRows o n)ᶜ := by
    ext x
    change (n^2 < rowLength x ∨ (n:ℝ)^2 < coordinateVariation o x.val.1.val) ↔
      ¬ (rowLength x ≤ n^2 ∧ coordinateVariation o x.val.1.val ≤ (n:ℝ)^2)
    simp only [not_and_or, not_le]
  have hmap := (measurableEmbedding_rowEmbed o).variation_map (μ := R.rows y)
  have hvar : (R.rows y).variation (retainedRows o n)ᶜ = Q.variation E := by
    rw [← hpre, ← Measure.map_apply (measurableEmbedding_rowEmbed o).measurable hE, ← hmap, he]
  exact hvar.trans_le hQ


end Bost.Index
