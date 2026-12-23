module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarKasparovCompactCommutator
public import Bost.LocallyCompact.KasparovAveragingCompact

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


local notation "E" => c.E


omit [PartialOrder B] [StarOrderedRing B] [α.PreservesStar] [α.StronglyContinuous]
    [β.PreservesStar] [β.StronglyContinuous] [μ.InnerRegular] [SFinite μ] in
theorem continuous_translate_haarAverageDifference (w v : Lp ℝ 1 μ) :
    Continuous fun g : G => (E).translate g
      ((E).averageAdjointableL1 μ c.operator w - (E).averageAdjointableL1 μ c.operator v) := by
  have hw := (E).continuous_translate_averageAdjointableL1 μ c.operator w
  have hv := (E).continuous_translate_averageAdjointableL1 μ c.operator v
  refine (hw.sub hv).congr fun g => ?_
  apply Subtype.ext
  exact (map_sub ((E).translateMap g) _ _).symm

omit [T2Space G] [LocallyCompactSpace G] [PartialOrder B] [StarOrderedRing B] [α.PreservesStar]
    [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous] [μ.IsHaarMeasure]
    [μ.InnerRegular] [SFinite μ] in
theorem averageDifference_mul_mem_compact (w v : Lp ℝ 1 μ)
    (hw : (∫ g, w g ∂μ) = 1) (hv : (∫ g, v g ∂μ) = 1) (a : A) :
    ((E).averageAdjointableL1 μ c.operator w - (E).averageAdjointableL1 μ c.operator v).val *
      c.representation a ∈ (E).hilbert.compactOperators := by
  let Fw := (E).averageOperatorL1 μ c.operator.val w
  let Fv := (E).averageOperatorL1 μ c.operator.val v
  let F := c.operator.val
  have he : Fw-Fv = (Fw-F)-(Fv-F) := by abel
  change (Fw-Fv)*c.representation a ∈ (E).hilbert.compactOperators
  rw [he, sub_mul]
  exact (E).hilbert.compactOperators.sub_mem (c.averageOperatorL1_sub_mul_mem_compact μ w hw a)
    (c.averageOperatorL1_sub_mul_mem_compact μ v hv a)

def haarRegularAverageDifference_has_compactAction (w v : Lp ℝ 1 μ)
    (hw : (∫ g, w g ∂μ) = 1) (hv : (∫ g, v g ∂μ) = 1) (f : HaarCrossedProduct α μ) :=
  c.haarRegularLocalization_has_compactAction μ
    ((E).averageAdjointableL1 μ c.operator w - (E).averageAdjointableL1 μ c.operator v)
    (averageDifference_mul_mem_compact c μ w v hw hv) (continuous_translate_haarAverageDifference c μ w v) f

end Bost.Analytic.ContinuousKasparovCycle
