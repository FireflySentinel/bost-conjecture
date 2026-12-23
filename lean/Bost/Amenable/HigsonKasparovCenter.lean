module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Compactness.LocallyCompact

@[expose] public noncomputable section

open Set Filter Topology Metric

namespace Bost.Amenable.HigsonKasparov

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev WeakVectors := WeakDual ℝ H

def vectorRadius (p : WeakVectors H) : ℝ := ‖WeakDual.toStrongDual p‖ ^ 2

theorem vectorRadius_nonneg (p : WeakVectors H) : 0 ≤ vectorRadius H p := by
  exact sq_nonneg _

theorem vectorRadius_le_iff (p : WeakVectors H) {r : ℝ} (hr : 0 ≤ r) :
    vectorRadius H p ≤ r ↔ ‖WeakDual.toStrongDual p‖ ≤ Real.sqrt r := by
  unfold vectorRadius
  rw [← Real.le_sqrt (norm_nonneg _) hr]

theorem vectorRadius_lowerSemicontinuous : LowerSemicontinuous (vectorRadius H) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  by_cases hr : 0 ≤ r
  · have he : vectorRadius H ⁻¹' Iic r =
        WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) (Real.sqrt r) := by
      ext p
      change vectorRadius H p ≤ r ↔ WeakDual.toStrongDual p ∈ closedBall _ _
      rw [mem_closedBall_zero_iff,vectorRadius_le_iff H p hr]
    rw [he]
    exact WeakDual.isClosed_closedBall 0 _
  · have he : vectorRadius H ⁻¹' Iic r = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun p hp => hr ((vectorRadius_nonneg H p).trans hp)
    rw [he]
    exact isClosed_empty

def centerSet : Set ((WeakVectors H × WeakVectors H) × ℝ) :=
  {z | vectorRadius H z.1.1 + vectorRadius H z.1.2 ≤ z.2}

abbrev Center := centerSet H

theorem isClosed_centerSet : IsClosed (centerSet H) := by
  exact (((vectorRadius_lowerSemicontinuous H).comp continuous_fst).add
    ((vectorRadius_lowerSemicontinuous H).comp continuous_snd)).isClosed_epigraph

def height (z : Center H) : ℝ := z.val.2

theorem continuous_height : Continuous (height H) :=
  continuous_snd.comp continuous_subtype_val

theorem height_nonneg (z : Center H) : 0 ≤ height H z :=
  (add_nonneg (vectorRadius_nonneg H z.val.1.1) (vectorRadius_nonneg H z.val.1.2)).trans z.property

theorem first_norm_le_height (z : Center H) :
    ‖WeakDual.toStrongDual z.val.1.1‖ ≤ Real.sqrt (height H z) := by
  apply (vectorRadius_le_iff H z.val.1.1 (height_nonneg H z)).mp
  exact (le_add_of_nonneg_right (vectorRadius_nonneg H z.val.1.2)).trans z.property

theorem second_norm_le_height (z : Center H) :
    ‖WeakDual.toStrongDual z.val.1.2‖ ≤ Real.sqrt (height H z) := by
  apply (vectorRadius_le_iff H z.val.1.2 (height_nonneg H z)).mp
  exact (le_add_of_nonneg_left (vectorRadius_nonneg H z.val.1.1)).trans z.property

theorem isCompact_height_sublevel (r : ℝ) : IsCompact (height H ⁻¹' Iic r) := by
  let B : Set (WeakVectors H) := WeakDual.toStrongDual ⁻¹'
    closedBall (0 : StrongDual ℝ H) (Real.sqrt r)
  have hB : IsCompact B := WeakDual.isCompact_closedBall 0 _
  have hK : IsCompact ((B ×ˢ B) ×ˢ Icc 0 r) := (hB.prod hB).prod isCompact_Icc
  have hsub :
      height H ⁻¹' Iic r ⊆ Subtype.val ⁻¹' ((B ×ˢ B) ×ˢ Icc 0 r) := by
    intro z hz
    have hh : height H z ≤ r := hz
    have hp : z.val.1.1 ∈ B := mem_closedBall_zero_iff.mpr
      ((first_norm_le_height H z).trans (Real.sqrt_le_sqrt hh))
    have hq : z.val.1.2 ∈ B := mem_closedBall_zero_iff.mpr
      ((second_norm_le_height H z).trans (Real.sqrt_le_sqrt hh))
    exact ⟨⟨hp,hq⟩,height_nonneg H z,hh⟩
  exact ((isClosed_centerSet H).isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hK).of_isClosed_subset
    (isClosed_Iic.preimage (continuous_height H)) hsub

instance : WeaklyLocallyCompactSpace (Center H) where
  exists_compact_mem_nhds z := by
    refine ⟨height H ⁻¹' Iic (height H z+1),isCompact_height_sublevel H _,?_⟩
    have he : height H ⁻¹' Iio (height H z+1) ∈ 𝓝 z :=
      ((isOpen_Iio.preimage (continuous_height H)).mem_nhds (by
        change height H z < height H z+1
        linarith))
    exact Filter.mem_of_superset he (preimage_mono Iio_subset_Iic_self)

end Bost.Amenable.HigsonKasparov
