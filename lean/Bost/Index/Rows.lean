module

public import Bost.Index.Layer
public import Bost.Index.RowAction
public import Bost.LocallyCompact.HaarMarkedWindowSupport
public import Bost.LocallyCompact.HaarMarkedRowSeries

@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.VectorMeasure
open scoped NNReal ENNReal Topology

namespace Bost.Index

open Bost.LocallyCompact Bost.LocallyCompact.Timeline Bost.LocallyCompact.HaarWords
  Bost.LocallyCompact.VectorKernelSampling

section Read

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [PseudoMetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X]
  [DecidableEq X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]

def baseWindow (o : X) : MarkedWindow X := ((o, 0, fun _ => (0, o)), ∅)

omit [PseudoMetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X] [DecidableEq X] in
theorem baseWindow_good (o : X) :
    (baseWindow o).1 ∈ ReducedWindow o ∧ (baseWindow o).2 ⊆ Finset.range (baseWindow o).1.2.1 :=
  ⟨⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun _ j _ hj => absurd hj (Nat.not_lt_zero j),
    fun h => absurd h (lt_irrefl 0), fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩,
    Finset.empty_subset _⟩

def LongSet (m : ℕ) : Set (WordLayerDomain G m) := {z | 1 ≤ ∑ j, (z.2 j : ℝ) ∧ ∀ j, (0:ℝ) < z.2 j}

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
theorem measurableSet_longSet (m : ℕ) : MeasurableSet (LongSet (G := G) m) := by
  have hs : Measurable fun z : WordLayerDomain G m => ∑ j, (z.2 j : ℝ) :=
    Finset.measurable_sum _ fun j _ =>
      NNReal.continuous_coe.measurable.comp ((measurable_pi_apply j).comp measurable_snd)
  have hj : ∀ j : Fin m, MeasurableSet {z : WordLayerDomain G m | (0:ℝ) < z.2 j} := fun j =>
    measurableSet_lt measurable_const
      (NNReal.continuous_coe.measurable.comp ((measurable_pi_apply j).comp measurable_snd))
  have he : LongSet (G := G) m = {z | 1 ≤ ∑ j, (z.2 j : ℝ)} ∩ ⋂ j, {z | (0:ℝ) < z.2 j} := by
    ext z
    simp only [LongSet, mem_inter_iff, mem_iInter]
    rfl
  rw [he]
  exact (measurableSet_le measurable_const hs).inter (MeasurableSet.iInter hj)

def readWindow (o : X) (m : ℕ) (J : Finset ℤ) (z : WordLayerDomain G m) : MarkedWindow X :=
  open scoped Classical in
  if z ∈ LongSet m ∧ ∀ i ∈ J, 0 < i then
    markedNormalizedWindow o (fun _ : Fin 1 => o) (fun _ : Fin 0 => (0:ℝ)) 0 J z.1 z.2
  else baseWindow o

omit [IsIsometricSMul G X] in
theorem readWindow_good (o : X) (m : ℕ) (J : Finset ℤ) (z : WordLayerDomain G m) :
    (readWindow o m J z).1 ∈ ReducedWindow o ∧
      (readWindow o m J z).2 ⊆ Finset.range (readWindow o m J z).1.2.1 := by
  classical
  unfold readWindow
  split_ifs with h
  · exact markedNormalizedWindow_reduced_of_long o _ _ 0 J h.2 z.1 z.2 (fun i => Fin.elim0 i)
      h.1.1 h.1.2
  · exact baseWindow_good o

omit [IsIsometricSMul G X] in
theorem measurable_readWindow (o : X) (m : ℕ) (J : Finset ℤ) :
    Measurable (readWindow (G := G) o m J) := by
  classical
  by_cases hJ : ∀ i ∈ J, 0 < i
  · have he : readWindow (G := G) o m J = (LongSet m).piecewise
        (fun z => markedNormalizedWindow o (fun _ : Fin 1 => o) (fun _ : Fin 0 => (0:ℝ)) 0 J z.1 z.2)
        (fun _ => baseWindow o) := by
      funext z
      unfold readWindow
      by_cases hz : z ∈ LongSet m
      · rw [piecewise_eq_of_mem _ _ _ hz]
        exact ite_eq_left_iff.mpr fun h => absurd ⟨hz, hJ⟩ h
      · simp only [hz, false_and, ↓reduceIte, piecewise_eq_of_notMem _ _ _ hz]
    rw [he]
    exact Measurable.piecewise (measurableSet_longSet m)
      (measurable_markedNormalizedWindow o _ _ 0 J) measurable_const
  · have he : readWindow (G := G) o m J = fun _ => baseWindow o := by
      funext z
      unfold readWindow
      simp only [hJ, and_false, ↓reduceIte]
    rw [he]
    exact measurable_const

variable [MeasurableSingletonClass X]

def readRow (o : X) (m : ℕ) (J : Finset ℤ) (z : WordLayerDomain G m) : RowIndex o :=
  ⟨(⟨(readWindow o m J z).1, (readWindow_good o m J z).1⟩, (readWindow o m J z).2),
    (readWindow_good o m J z).2⟩

omit [MeasurableSingletonClass X] [IsIsometricSMul G X] in
theorem readRow_val (o : X) (m : ℕ) (J : Finset ℤ) (z : WordLayerDomain G m) :
    ((readRow o m J z).val.1.val, (readRow o m J z).val.2) = readWindow o m J z := rfl

omit [MeasurableSingletonClass X] [IsIsometricSMul G X] in
theorem measurable_readRow (o : X) (m : ℕ) (J : Finset ℤ) :
    Measurable (readRow (G := G) o m J) := by
  have h := measurable_readWindow (G := G) o m J
  exact (h.fst.subtype_mk.prodMk h.snd).subtype_mk

end Read

section Kernel

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [PseudoMetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X]
  [DecidableEq X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]
  [MeasurableSingletonClass X]
  {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

variable (o : X) (Λ : (m : ℕ) → VectorMeasure (WordLayerDomain G m) D)
  (k : (m : ℕ) → WordMark m → RowIndex o × WordLayerDomain G m → ℝ)

def termRow (m : ℕ) (y : RowIndex o) : VectorMeasure (RowIndex o) D :=
  ∑ J : WordMark m, layer (Λ m) (k m J) (fun p => readRow o m J.val p.2) y

def termMass (m : ℕ) (y : RowIndex o) : ℝ :=
  ∑ J : WordMark m, (∫⁻ z, ‖k m J (y, z)‖ₑ ∂(Λ m).variation).toReal

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [PseudoMetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X] [DecidableEq X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X] [MeasurableSingletonClass X] [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem termMass_nonneg (m : ℕ) (y : RowIndex o) : 0 ≤ termMass o Λ k m y :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

structure Admissible (M : ℝ≥0) : Prop where
  finite : ∀ m, IsFiniteMeasure (Λ m).variation
  measurable : ∀ m J, Measurable (k m J)
  lintegral : ∀ m J y, ∫⁻ z, ‖k m J (y, z)‖ₑ ∂(Λ m).variation ≠ ∞
  summable : ∀ y, Summable fun m => termMass o Λ k m y
  mass : ∀ y, ∑' m, termMass o Λ k m y ≤ M

variable {o Λ k}

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [BorelSpace G] [PseudoMetricSpace X] [DiscreteTopology X] [BorelSpace X] [Countable X]
    [DecidableEq X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]
    [MeasurableSingletonClass X] [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem admissible_of_uniform_layer_bound {M : ℝ≥0} (c : ℕ → ℝ)
    (hfin : ∀ m, IsFiniteMeasure (Λ m).variation)
    (hkm : ∀ m J, Measurable (k m J))
    (hc : ∀ m, 0 ≤ c m)
    (hb : ∀ m J y, ∫⁻ z, ‖k m J (y, z)‖ₑ ∂(Λ m).variation ≤ ENNReal.ofReal (c m))
    (hs : Summable fun m => (2:ℝ)^m * c m)
    (hM : ∑' m, (2:ℝ)^m * c m ≤ M) :
    Admissible o Λ k M := by
  have hlt (m : ℕ) (J : WordMark m) (y : RowIndex o) :
      ∫⁻ z, ‖k m J (y, z)‖ₑ ∂(Λ m).variation < ∞ :=
    (hb m J y).trans_lt ENNReal.ofReal_lt_top
  have hmass (m : ℕ) (y : RowIndex o) : termMass o Λ k m y ≤ (2:ℝ)^m * c m := by
    have hcard : (Fintype.card (WordMark m) : ℝ) ≤ 2^m := by
      simpa only [WordMark, Fintype.card_coe] using card_wordMarks_le m
    calc termMass o Λ k m y ≤ ∑ _ : WordMark m, c m := by
          apply Finset.sum_le_sum
          intro J _
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb m J y)).trans_eq
            (ENNReal.toReal_ofReal (hc m))
      _ = (Fintype.card (WordMark m) : ℝ) * c m := by simp
      _ ≤ (2:ℝ)^m * c m := mul_le_mul_of_nonneg_right hcard (hc m)
  have hs' (y : RowIndex o) : Summable fun m => termMass o Λ k m y :=
    Summable.of_nonneg_of_le (fun m => termMass_nonneg o Λ k m y) (fun m => hmass m y) hs
  exact ⟨hfin, hkm, fun m J y => (hlt m J y).ne, hs',
    fun y => ((hs' y).tsum_le_tsum (fun m => hmass m y) hs).trans hM⟩

omit [CompleteSpace D] in
omit [MeasurableSingletonClass X] [IsIsometricSMul G X] in
theorem Admissible.variation_termRow_le {M : ℝ≥0} (h : Admissible o Λ k M) (m : ℕ) (y : RowIndex o) :
    (termRow o Λ k m y).variation univ ≤ ENNReal.ofReal (termMass o Λ k m y) := by
  refine (variation_finsetSum_le _ _).trans ?_
  rw [termMass, ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [ENNReal.ofReal_toReal (h.lintegral m J y)]
  exact variation_layer_le ((measurable_readRow o m J.val).comp measurable_snd) y

omit [CompleteSpace D] in
omit [MeasurableSingletonClass X] [IsIsometricSMul G X] in
theorem Admissible.measurable_termRow {M : ℝ≥0} (h : Admissible o Λ k M) (m : ℕ) {E : Set (RowIndex o)}
    (hE : MeasurableSet E) : StronglyMeasurable fun y => termRow o Λ k m y E := by
  have : IsFiniteMeasure (Λ m).variation := h.finite m
  have e : (fun y => termRow o Λ k m y E) =
      fun y => ∑ J : WordMark m, layer (Λ m) (k m J) (fun p => readRow o m J.val p.2) y E := by
    funext y
    simp only [termRow, FunLike.coe_sum, Finset.sum_apply]
  rw [e]
  refine Finset.stronglyMeasurable_fun_sum _ fun J _ => ?_
  exact stronglyMeasurable_layer ((measurable_readRow o m J.val).comp measurable_snd)
    (h.measurable m J) (fun y => ⟨((h.measurable m J).comp measurable_prodMk_left).aestronglyMeasurable,
      (h.lintegral m J y).lt_top⟩) hE

def Admissible.rows {M : ℝ≥0} (h : Admissible o Λ k M) : BoundedRows (RowIndex o) D M :=
  ofSeries (termRow o Λ k) (fun m _ hE => h.measurable_termRow m hE) (termMass o Λ k)
    (termMass_nonneg o Λ k) h.variation_termRow_le h.summable h.mass

omit [MeasurableSingletonClass X] [IsIsometricSMul G X] in
theorem Admissible.rows_apply {M : ℝ≥0} (h : Admissible o Λ k M) (y : RowIndex o) (E : Set (RowIndex o)) :
    h.rows.rows y E = ∑' m, ∑ J : WordMark m, layer (Λ m) (k m J) (fun p => readRow o m J.val p.2) y E := by
  rw [Admissible.rows, ofSeries_rows]
  simp only [termRow, FunLike.coe_sum, Finset.sum_apply]

omit [MeasurableSingletonClass X] [IsIsometricSMul G X] in
theorem Admissible.rows_eq_zero {M : ℝ≥0} (h : Admissible o Λ k M) (y : RowIndex o) {E : Set (RowIndex o)}
    (hz : ∀ m J z, readRow o m J.val z ∈ E → k m J (y, z) = 0) : h.rows.rows y E = 0 := by
  rw [h.rows_apply]
  refine (tsum_congr fun m => Finset.sum_eq_zero fun J _ => ?_).trans tsum_zero
  exact layer_eq_zero ((measurable_readRow o m J.val).comp measurable_snd) y (hz m J)

def maskCoefficient (k : (m : ℕ) → WordMark m → RowIndex o × WordLayerDomain G m → ℝ)
    (H : (m : ℕ) → WordMark m → Set (WordLayerDomain G m))
    (m : ℕ) (J : WordMark m) (z : RowIndex o × WordLayerDomain G m) : ℝ :=
  (Prod.snd ⁻¹' H m J).indicator (k m J) z

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [BorelSpace G] [PseudoMetricSpace X] [DiscreteTopology X] [BorelSpace X] [Countable X]
    [DecidableEq X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]
    [MeasurableSingletonClass X] [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem Admissible.mask {M : ℝ≥0} (h : Admissible o Λ k M)
    (H : (m : ℕ) → WordMark m → Set (WordLayerDomain G m)) (hH : ∀ m J, MeasurableSet (H m J)) :
    Admissible o Λ (maskCoefficient k H) M := by
  have hle (m : ℕ) (J : WordMark m) (y : RowIndex o) :
      ∫⁻ z, ‖maskCoefficient k H m J (y,z)‖ₑ ∂(Λ m).variation ≤
        ∫⁻ z, ‖k m J (y,z)‖ₑ ∂(Λ m).variation := by
    apply lintegral_mono
    intro z
    change ‖maskCoefficient k H m J (y,z)‖ₑ ≤ ‖k m J (y,z)‖ₑ
    by_cases hz : z ∈ H m J
    · rw [maskCoefficient, indicator_of_mem (show (y,z) ∈ Prod.snd ⁻¹' H m J from hz)]
    · rw [maskCoefficient, indicator_of_notMem (show (y,z) ∉ Prod.snd ⁻¹' H m J from hz), enorm_zero]
      exact zero_le
  have hmass (m : ℕ) (y : RowIndex o) :
      termMass o Λ (maskCoefficient k H) m y ≤ termMass o Λ k m y := by
    apply Finset.sum_le_sum
    intro J _
    exact ENNReal.toReal_mono (h.lintegral m J y) (hle m J y)
  have hs (y) : Summable (fun m => termMass o Λ (maskCoefficient k H) m y) :=
    Summable.of_nonneg_of_le (fun m => termMass_nonneg o Λ _ m y) (fun m => hmass m y) (h.summable y)
  exact ⟨h.finite, fun m J => (h.measurable m J).indicator (measurable_snd (hH m J)),
    fun m J y => ne_top_of_le_ne_top (h.lintegral m J y) (hle m J y), hs,
    fun y => ((hs y).tsum_le_tsum (fun m => hmass m y) (h.summable y)).trans (h.mass y)⟩

end Kernel

end Bost.Index

namespace Bost.Index

open Bost.An Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact
  Bost.LocallyCompact.HaarWords Bost.LocallyCompact.VectorKernelSampling

section Grading

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [PseudoMetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X]
  [DecidableEq X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]
  [MeasurableSingletonClass X] {o : X}

omit [PseudoMetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem rowMarks_card (y : RowIndex o) : (rowMarks y).card = y.val.2.card := by
  apply Finset.card_image_of_injOn
  intro a _ b _ e
  change (a : ℤ) - rowLength y = (b : ℤ) - rowLength y at e
  have he : (a : ℤ) = (b : ℤ) := by omega
  exact_mod_cast he

def rowParity (y : RowIndex o) : ZMod 2 := y.val.2.card

def rowCoefficient (σ : X → G) (C : Conn G) (kind : ResidualKind)
    (n ζ κ b : ℝ) (m : ℕ) (J : WordMark m) (p : RowIndex o × WordLayerDomain G m) : ℝ :=
  let y := p.1
  let z := p.2
  let y' := readRow o m J.val z
  open scoped Classical in
  if z ∈ LongSet m ∧ y'.val.2.card = J.val.card then
    (ζ*n)^J.val.card/(ζ*n)^(rowMarks y).card *
      Real.exp (κ * (Timeline.coordinateVariation o y'.val.1.val -
        Timeline.coordinateVariation o y.val.1.val) - b * totalLength (displacement o) (m+1) z.1) *
      residualWordCoefficient kind C (rowHistory σ y) (rowTimes y) (rowMarks y) J.val z.1 z.2
  else 0

omit [MeasurableSingletonClass X] [IsIsometricSMul G X] in
theorem rowCoefficient_even_parity {σ : X → G} {C : Conn G} {n ζ κ b : ℝ}
    {m : ℕ} {J : WordMark m} {y : RowIndex o} {z : WordLayerDomain G m}
    (h : rowCoefficient σ C .even n ζ κ b m J (y,z) ≠ 0) :
    rowParity (readRow o m J.val z) = rowParity y := by
  unfold rowCoefficient at h
  dsimp only at h
  split at h
  next hc =>
    have hentry : entry (residualWordForm .even C (rowHistory σ y) (rowTimes y) z.1 z.2)
      m (rowMarks y) J.val ≠ 0 := by
      intro he
      apply h
      simp [residualWordCoefficient, he]
    have hdeg := entry_degree (degree_R C (tame_kernelLabels (rowHistory σ y) z.1)
      (kernelTimes (rowTimes y) z.2) m 0) (rowMarks_neg y) hentry
    unfold rowParity
    rw [hc.2, ← rowMarks_card y]
    apply (ZMod.val_injective 2)
    simp only [ZMod.val_natCast]
    omega
  next => exact (h rfl).elim

omit [MeasurableSingletonClass X] [IsIsometricSMul G X] in
theorem rowCoefficient_odd_parity {σ : X → G} {C : Conn G} {n ζ κ b : ℝ}
    {m : ℕ} {J : WordMark m} {y : RowIndex o} {z : WordLayerDomain G m}
    (h : rowCoefficient σ C .odd n ζ κ b m J (y,z) ≠ 0) :
    rowParity (readRow o m J.val z) ≠ rowParity y := by
  unfold rowCoefficient at h
  dsimp only at h
  split at h
  next hc =>
    have hentry : entry (residualWordForm .odd C (rowHistory σ y) (rowTimes y) z.1 z.2)
      m (rowMarks y) J.val ≠ 0 := by
      intro he
      apply h
      simp [residualWordCoefficient, he]
    have hdeg := entry_degree (degree_S C (tame_kernelLabels (rowHistory σ y) z.1)
      (kernelTimes (rowTimes y) z.2) m 0) (rowMarks_neg y) hentry
    unfold rowParity
    rw [hc.2, ← rowMarks_card y]
    intro hEq
    have hmod := congrArg ZMod.val hEq
    simp only [ZMod.val_natCast] at hmod
    omega
  next => exact (h rfl).elim

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  (Λ : ∀ m, VectorMeasure (WordLayerDomain G m) D) (σ : X → G) (C : Conn G)
  (n ζ κ b : ℝ) {M : ℝ≥0}

omit [IsIsometricSMul G X] in
omit [MeasurableSingletonClass X] in
theorem rowCoefficient_even_rows (h : Admissible o Λ (rowCoefficient σ C .even n ζ κ b) M)
    (y : RowIndex o) (E : Set (RowIndex o)) (hE : ∀ z ∈ E, rowParity z ≠ rowParity y) :
    h.rows.rows y E = 0 := by
  apply h.rows_eq_zero y
  intro m J z hz
  by_contra he
  exact hE _ hz (rowCoefficient_even_parity he)

omit [IsIsometricSMul G X] in
omit [MeasurableSingletonClass X] in
theorem rowCoefficient_odd_rows (h : Admissible o Λ (rowCoefficient σ C .odd n ζ κ b) M)
    (y : RowIndex o) (E : Set (RowIndex o)) (hE : ∀ z ∈ E, rowParity z = rowParity y) :
    h.rows.rows y E = 0 := by
  apply h.rows_eq_zero y
  intro m J z hz
  by_contra he
  exact rowCoefficient_odd_parity he (hE _ hz)

end Grading

end Bost.Index

namespace Bost.Index

open Bost.An Bost.An.Ops Bost.An.Rows Bost.LocallyCompact Bost.LocallyCompact.HaarWords

section Measurability

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [PseudoMetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X]
  [DecidableEq X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]
  [MeasurableSingletonClass X] {o : X} {m : ℕ}

def wordCosetKey (o : X) (u : Fin (m+1) → HaarLabel G) : Fin (m+2) → X :=
  fun i => wordPrefix u i • o

omit [DecidableEq X] [IsIsometricSMul G X] [MeasurableSingletonClass X] in
theorem measurable_wordCosetKey (o : X) : Measurable (wordCosetKey (G := G) (m := m) o) :=
  (continuous_pi fun i => (continuous_wordPrefix i).smul continuous_const).measurable

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem groupValue_endpoint_prod (u : List (HaarLabel G)) :
    HaarLabel.groupValue (endpoint u) = (u.map HaarLabel.groupValue).prod := by
  induction u with
  | nil => rfl
  | cons u us ih => simp only [endpoint, HaarLabel.groupValue_mul, List.map_cons, List.prod_cons, ih]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
theorem kernelLabels_wordPrefix (x : History G) (u : Fin (m+1) → HaarLabel G)
    {i : ℤ} (hi : 0 < i) :
    kernelLabels x u i = wordPrefix u ⟨min (m+1) i.toNat, by omega⟩ := by
  unfold kernelLabels extendB wordPrefix groupEndpoint walk
  rw [ite_eq_right hi.not_ge, groupValue_endpoint_prod, List.map_ofFn]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn, min_comm]
  · intro j hj₁ hj₂
    simp only [List.getElem_take, List.getElem_ofFn, Function.comp_def]
    have he (j : Fin (m+1)) :
        (Fin.cons (α := fun _ => G) (HaarLabel.groupValue (u 0)) (fun i => HaarLabel.groupValue (u i.succ))) j =
          HaarLabel.groupValue (u j) := by
      refine Fin.cases ?_ (fun k => ?_) j <;> simp
    exact he _

omit [PseudoMetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [Countable X] [DecidableEq X]
    [MeasurableSingletonClass X] in
omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [BorelSpace X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X] in
theorem rowHistory_eq_of_key (σ : X → G) {y y' : RowIndex o} (h : rowLabelKey y = rowLabelKey y') :
    rowHistory σ y = rowHistory σ y' := by
  have hb : (rowHistory σ y).b = (rowHistory σ y').b :=
    funext fun i => congrArg σ (rowLabel_eq_of_key h i)
  generalize rowHistory σ y = x at hb ⊢
  generalize rowHistory σ y' = x' at hb ⊢
  cases x
  cases x'
  simp only at hb
  cases hb
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem measurable_residualWordCoefficient_initial {V : Type*} [MeasurableSpace V]
    (kind : ResidualKind) (C : Conn G) (x : History G) (v : ℤ → ℝ) (I J U : Finset ℤ)
    (u : Fin (m+1) → HaarLabel G) (clock : V → U.erase 0 → ℝ) (duration : V → Fin m → NNReal)
    (hclock : Measurable clock) (hdur : Measurable duration) :
    Measurable (fun z => residualWordCoefficient kind C x
      (Function.updateFinset v (U.erase 0) (clock z)) I J u (duration z)) := by
  let Ψ : ((U.erase 0) → ℝ) × (Fin m → NNReal) → ℝ := fun z =>
    residualWordCoefficient kind C x (Function.updateFinset v (U.erase 0) z.1) I J u z.2
  have hc : Continuous Ψ :=
    continuous_residualWordCoefficient_initial kind C x v I J U u Prod.fst Prod.snd continuous_fst continuous_snd
  have hm : Measurable Ψ := hc.measurable
  let f : V → ((U.erase 0) → ℝ) × (Fin m → NNReal) := fun z => (clock z, duration z)
  have hf : Measurable f := hclock.prodMk hdur
  change Measurable (Ψ ∘ f)
  exact hm.comp hf

omit [IsIsometricSMul G X] in
theorem measurable_residualRowCoefficient (σ : X → G) (C : Conn G)
    (hC : C.RespectsCosetLabels o) (kind : ResidualKind) (J : WordMark m) :
    Measurable fun p : RowIndex o × WordLayerDomain G m =>
      residualWordCoefficient kind C (rowHistory σ p.1) (rowTimes p.1) (rowMarks p.1) J.val p.2.1 p.2.2 := by
  classical
  let : MeasurableSpace (List X) := ⊤
  let Key := List X × Finset ℤ × (Fin (m+2) → X)
  let key : RowIndex o × (Fin (m+1) → HaarLabel G) → Key :=
    fun p => (rowLabelKey p.1, rowMarks p.1, wordCosetKey o p.2)
  have hkey : Measurable key :=
    (measurable_rowLabelKey.comp measurable_fst).prodMk
      ((measurable_rowMarks.comp measurable_fst).prodMk ((measurable_wordCosetKey o).comp measurable_snd))
  let base : Key → RowIndex o × (Fin (m+1) → HaarLabel G) := fun k =>
    if h : k ∈ range key then Classical.choose h else (readRow (G := G) o m J.val (fun _ => HaarLabel.star, fun _ => 0), fun _ => HaarLabel.star)
  have hbase (k : Key) (hk : k ∈ range key) : key (base k) = k := by
    rw [show base k = Classical.choose hk from dite_eq_left hk]
    exact Classical.choose_spec hk
  let F : (RowIndex o × WordLayerDomain G m) × Key → ℝ := fun p =>
    let y₀ := (base p.2).1
    let u₀ := (base p.2).2
    let U := Finset.Ico (-(rowLength y₀ : ℤ)) 0
    residualWordCoefficient kind C (rowHistory σ y₀)
      (Function.updateFinset (rowTimes y₀) (U.erase 0) (fun i => rowTimes p.1.1 i))
      (rowMarks y₀) J.val u₀ p.1.2.2
  have hF : Measurable F := by
    refine measurable_from_prod_countable_left fun k => ?_
    let y₀ := (base k).1
    let u₀ := (base k).2
    let U := Finset.Ico (-(rowLength y₀ : ℤ)) 0
    have hclock : Measurable (fun p : RowIndex o × WordLayerDomain G m =>
        (fun i : U.erase 0 => rowTimes p.1 i.val)) :=
      Measurable.of_eval fun i => (measurable_rowTimes i.val).comp measurable_fst
    have hdur : Measurable (fun p : RowIndex o × WordLayerDomain G m => p.2.2) :=
      measurable_snd.comp measurable_snd
    exact measurable_residualWordCoefficient_initial kind C (rowHistory σ y₀) (rowTimes y₀)
      (rowMarks y₀) J.val U u₀ _ _ hclock hdur
  let f : RowIndex o × WordLayerDomain G m → Key := fun p => key (p.1, p.2.1)
  have hf : Measurable f := hkey.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have he : Measurable (fun p : RowIndex o × WordLayerDomain G m => F (p, f p)) :=
    hF.comp (measurable_id.prodMk hf)
  convert he using 1
  funext p
  have hk : f p ∈ range key := ⟨(p.1, p.2.1), rfl⟩
  have h := hbase (f p) hk
  have hlabels : rowLabelKey (base (f p)).1 = rowLabelKey p.1 := congrArg Prod.fst h
  have hmarks : rowMarks (base (f p)).1 = rowMarks p.1 := congrArg (Prod.fst ∘ Prod.snd) h
  have hword : wordCosetKey o (base (f p)).2 = wordCosetKey o p.2.1 := congrArg (Prod.snd ∘ Prod.snd) h
  have hlength : rowLength (base (f p)).1 = rowLength p.1 := by
    have hh := congrArg List.length hlabels
    simp only [rowLabelKey, List.length_ofFn, Nat.add_right_cancel_iff] at hh
    exact hh
  change _ = residualWordCoefficient kind C (rowHistory σ (base (f p)).1)
    (Function.updateFinset (rowTimes (base (f p)).1) ((Finset.Ico (-(rowLength (base (f p)).1 : ℤ)) 0).erase 0)
      (fun i => rowTimes p.1 i)) (rowMarks (base (f p)).1) J.val (base (f p)).2 p.2.2
  rw [hlength, ← rowTimes_eq_update hlength.symm, rowHistory_eq_of_key σ hlabels, hmarks]
  apply residualWordCoefficient_congr hC
  intro i
  by_cases hi : 0 < i
  · rw [kernelLabels_wordPrefix _ _ hi, kernelLabels_wordPrefix _ _ hi]
    exact congrFun hword.symm _
  · simp [kernelLabels, extendB, le_of_not_gt hi]

omit [DecidableEq X] in
omit [DiscreteTopology X] [BorelSpace X] in
theorem measurable_rowVariation : Measurable fun y : RowIndex o => Timeline.coordinateVariation o y.val.1.val :=
  (Timeline.measurable_coordinateVariation o).comp (measurable_subtype_coe.comp
    (measurable_fst.comp measurable_subtype_coe))

omit [IsIsometricSMul G X] in
theorem measurable_rowCoefficient (σ : X → G) (C : Conn G) (hC : C.RespectsCosetLabels o)
    (kind : ResidualKind) (n ζ κ b : ℝ) (J : WordMark m) :
    Measurable (rowCoefficient σ C kind n ζ κ b (o := o) m J) := by
  classical
  have hread : Measurable (fun p : RowIndex o × WordLayerDomain G m => readRow o m J.val p.2) :=
    (measurable_readRow o m J.val).comp measurable_snd
  have hmarks : Measurable fun y : RowIndex o => y.val.2.card :=
    (measurable_of_countable (Finset.card : Finset ℕ → ℕ)).comp
      (measurable_snd.comp measurable_subtype_coe)
  have hpow : Measurable fun p : RowIndex o × WordLayerDomain G m => (ζ*n)^(rowMarks p.1).card :=
    (measurable_of_countable (fun I : Finset ℤ => (ζ*n)^I.card)).comp
      (measurable_rowMarks.comp measurable_fst)
  have hlen : Measurable fun p : RowIndex o × WordLayerDomain G m =>
      totalLength (displacement o) (m+1) p.2.1 := by
    unfold totalLength
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (continuous_const.dist (continuous_id.smul (continuous_const (y := o)))).measurable.comp
      (HaarLabel.measurable_groupValue.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
  unfold rowCoefficient
  dsimp only
  refine Measurable.ite (((measurableSet_longSet m).preimage measurable_snd).inter
    (measurableSet_eq_fun (hmarks.comp hread) measurable_const)) ?_ measurable_const
  refine ((measurable_const.div hpow).mul (Real.measurable_exp.comp ?_)).mul
    (measurable_residualRowCoefficient σ C hC kind J)
  exact (((measurable_rowVariation.comp hread).sub (measurable_rowVariation.comp measurable_fst)).const_mul κ).sub
    (hlen.const_mul b)

end Measurability

end Bost.Index
