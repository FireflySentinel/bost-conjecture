module

public import Bost.LocallyCompact.VectorKernelFubini
public import Bost.LocallyCompact.VectorKernelFiniteRelations

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.VectorMeasure
open scoped NNReal ENNReal

namespace Bost.Index

open Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling

variable {Y D : Type*} [MeasurableSpace Y] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

def act {M : ℝ≥0} (K : BoundedRows Y D M) (f : Y → D) (y : Y) : D :=
  ∫ᵛ z, f z ∂[rowMul; K.rows y]

def Bounded (f : Y → D) : Prop := StronglyMeasurable f ∧ ∃ C, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C

structure Separating (T : Set (Y → D)) : Prop where
  bounded : ∀ f ∈ T, Bounded f
  sep : ∀ (μ ν : VectorMeasure Y D) [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation],
    (∀ f ∈ T, ∫ᵛ z, f z ∂[rowMul; μ] = ∫ᵛ z, f z ∂[rowMul; ν]) → μ = ν

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem Bounded.integrable {f : Y → D} (hf : Bounded f) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable f μ :=
  let ⟨hm, C, _, hb⟩ := hf
  Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb)

namespace BoundedRows

variable {M N : ℝ≥0}

instance finiteRows (K : BoundedRows Y D M) (y : Y) : IsFiniteMeasure (K.rows y).variation :=
  ⟨(K.mass y).trans_lt ENNReal.coe_lt_top⟩

theorem comp_rows (K : BoundedRows Y D M) (L : BoundedRows Y D N) (y : Y) :
    (K.comp L).rows y = composeRow (K.rows y) L.rows L.mass L.measurable_eval := rfl

theorem act_spec (K : BoundedRows Y D M) (L : BoundedRows Y D N) {f : Y → D} (hf : Bounded f)
    (y : Y) : StronglyMeasurable (act L f) ∧ act (K.comp L) f y = act K (act L f) y := by
  obtain ⟨hm, C, hC, hb⟩ := hf
  have h := integral_composeRow (K.rows y) L.rows L.mass L.measurable_eval f hm hC hb
  refine ⟨h.1, ?_⟩
  unfold act
  rw [comp_rows]
  exact h.2

omit [CompleteSpace D] in
theorem norm_act_le (K : BoundedRows Y D M) {f : Y → D} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y, ‖f y‖ ≤ C) (y : Y) : ‖act K f y‖ ≤ C * M := by
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (μ := K.rows y) (B := rowMul)
    (ae_of_all _ hb)).trans ?_
  have hv : (K.rows y).variation.real univ ≤ M := by
    simpa only [Measure.real, ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top (K.mass y)
  calc C * ‖(rowMul : D →L[ℝ] D →L[ℝ] D)‖ * (K.rows y).variation.real univ ≤ C * 1 * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left norm_rowMul_le hC) hv (by positivity)
          (by positivity)
    _ = C * M := by rw [mul_one]

theorem bounded_act (K : BoundedRows Y D M) {f : Y → D} (hf : Bounded f) : Bounded (act K f) := by
  obtain ⟨hm, C, hC, hb⟩ := hf
  refine ⟨?_, C * M, by positivity, norm_act_le K hC hb⟩
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y⟩⟩
  · exact ⟨fun _ => SimpleFunc.const Y 0, fun y => isEmptyElim y⟩
  · exact (act_spec K K ⟨hm, C, hC, hb⟩ y).1

theorem act_comp (K : BoundedRows Y D M) (L : BoundedRows Y D N) {f : Y → D} (hf : Bounded f) :
    act (K.comp L) f = act K (act L f) :=
  funext fun y => (act_spec K L hf y).2

end BoundedRows

open BoundedRows in
theorem relations_of_tests {M : ℝ≥0} (R S : BoundedRows Y D M) {T : Set (Y → D)}
    (hT : Separating T)
    (hc : ∀ f ∈ T, act R (act S f) = act S (act R f))
    (hs : ∀ f ∈ T, act S (act S f) + act R (act R (act R f)) = act R (act R f)) (y : Y) :
    (R.comp S).rows y = (S.comp R).rows y ∧
      (S.comp S).rows y = (R.comp R).rows y - ((R.comp R).comp R).rows y := by
  constructor
  · refine hT.sep _ _ fun f hf => ?_
    have h := congrFun (hc f hf) y
    rw [← act_comp _ _ (hT.bounded f hf), ← act_comp _ _ (hT.bounded f hf)] at h
    exact h
  · rw [eq_sub_iff_add_eq]
    have : IsFiniteMeasure ((S.comp S).rows y + ((R.comp R).comp R).rows y).variation :=
      ⟨(Measure.le_iff'.mp (variation_add_le (μ := (S.comp S).rows y)
        (ν := ((R.comp R).comp R).rows y)) univ).trans_lt (by
          rw [Measure.add_apply]
          exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩)⟩
    refine hT.sep _ _ fun f hf => ?_
    have hb := hT.bounded f hf
    have h := congrFun (hs f hf) y
    rw [← act_comp _ _ hb, ← act_comp _ _ (bounded_act R hb), ← act_comp _ _ hb,
      ← act_comp _ _ hb] at h
    rw [VectorMeasure.integral_add_vectorMeasure (hb.integrable _) (hb.integrable _)]
    exact h

end Bost.Index
