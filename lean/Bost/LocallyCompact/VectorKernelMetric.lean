module

public import Bost.LocallyCompact.VectorKernelRestriction
public import Mathlib.MeasureTheory.VectorMeasure.TotalVariation

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal Topology

namespace Bost.LocallyCompact.VectorKernelSampling

section Variation

variable {X D : Type*} [MeasurableSpace X] [NormedAddCommGroup D]

def FiniteVariationRow (X D : Type*) [MeasurableSpace X] [NormedAddCommGroup D] :=
  {K : VectorMeasure X D // K.variation univ < ∞}

namespace FiniteVariationRow

theorem etvDist_lt_top (K L : FiniteVariationRow X D) : VectorMeasure.etvDist K.val L.val < ∞ := by
  refine (VectorMeasure.etvDist_triangle K.val 0 L.val).trans_lt ?_
  rw [VectorMeasure.etvDist_zero_right,VectorMeasure.etvDist_zero_left,ENNReal.add_lt_top]
  exact ⟨K.property,L.property⟩

instance : MetricSpace (FiniteVariationRow X D) where
  dist K L := (VectorMeasure.etvDist K.val L.val).toReal
  dist_self K := by simp only [VectorMeasure.etvDist_self,ENNReal.toReal_zero]
  dist_comm K L := congrArg ENNReal.toReal (VectorMeasure.etvDist_comm K.val L.val)
  dist_triangle K L Q := by
    have hKL := (etvDist_lt_top K L).ne
    have hLQ := (etvDist_lt_top L Q).ne
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hKL,hLQ⟩) (VectorMeasure.etvDist_triangle K.val L.val Q.val)
    simpa only [ENNReal.toReal_add hKL hLQ] using h
  eq_of_dist_eq_zero := by
    intro K L h
    apply Subtype.ext
    have he := ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (etvDist_lt_top K L).ne
    exact (VectorMeasure.etvDist_eq_zero_iff _ _).mp he

theorem variation_sub_le_iff_dist_le (K L : FiniteVariationRow X D) (ε : ℝ≥0) :
    (K.val-L.val).variation univ ≤ ε ↔ dist K L ≤ (ε:ℝ) := by
  change VectorMeasure.etvDist K.val L.val ≤ (ε:ℝ≥0∞) ↔ _
  rw [← ENNReal.toReal_le_toReal (etvDist_lt_top K L).ne ENNReal.coe_ne_top,ENNReal.coe_toReal]
  rfl

theorem lipschitzWith_eval (E : Set X) : LipschitzWith 1 (fun K : FiniteVariationRow X D => K.val E) := by
  refine LipschitzWith.of_dist_le_mul fun K L => ?_
  have : IsFiniteMeasure (K.val-L.val).variation := ⟨etvDist_lt_top K L⟩
  rw [NNReal.coe_one,one_mul,dist_eq_norm,← _root_.sub_apply]
  exact (norm_measure_le_variation (μ := K.val-L.val) (E := E)).trans
    (ENNReal.toReal_mono (etvDist_lt_top K L).ne (measure_mono (subset_univ E)))

theorem tendsto_of_variation_zero {S : Type*} {l : Filter S}
    {K : S → FiniteVariationRow X D} {Q : FiniteVariationRow X D}
    (h : Tendsto (fun s => ((K s).val-Q.val).variation univ) l (𝓝 0)) : Tendsto K l (𝓝 Q) := by
  have hd : Tendsto (fun s => dist (K s) Q) l (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ fun s => ((K s).val-Q.val).variation univ) l (𝓝 0)
    simpa only [ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  exact tendsto_iff_dist_tendsto_zero.mpr hd

end FiniteVariationRow

end Variation

variable {X D : Type*} [MeasurableSpace X] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

def BoundedRows.toFiniteVariation {M : ℝ≥0} (K : BoundedRows X D M) (x : X) : FiniteVariationRow X D :=
  ⟨K.rows x,(K.mass x).trans_lt ENNReal.coe_lt_top⟩

end Bost.LocallyCompact.VectorKernelSampling
