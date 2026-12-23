module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.Analytic.KasparovLocalizedPerturbation
public import Bost.LocallyCompact.HaarKasparovSmoothedIndependence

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


omit [T2Space G] [LocallyCompactSpace G] [PartialOrder B] [StarOrderedRing B] [α.PreservesStar]
    [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous] [μ.IsHaarMeasure]
    [μ.InnerRegular] [SFinite μ] in
theorem mul_averageDifference_mem_compact (w v : Lp ℝ 1 μ)
    (hw : (∫ g, w g ∂μ) = 1) (hv : (∫ g, v g ∂μ) = 1) (a : A) :
    c.representation a * ((E).averageAdjointableL1 μ c.operator w -
      (E).averageAdjointableL1 μ c.operator v).val ∈ (E).hilbert.compactOperators := by
  let Fw := (E).averageOperatorL1 μ c.operator.val w
  let Fv := (E).averageOperatorL1 μ c.operator.val v
  let F := c.operator.val
  have he : Fw-Fv = (Fw-F)-(Fv-F) := by abel
  change c.representation a*(Fw-Fv) ∈ (E).hilbert.compactOperators
  rw [he, mul_sub]
  exact (E).hilbert.compactOperators.sub_mem (c.mul_averageOperatorL1_sub_mem_compact μ w hw a)
    (c.mul_averageOperatorL1_sub_mem_compact μ v hv a)

theorem continuous_translate_star_haarAverageDifference (w v : Lp ℝ 1 μ) :
    Continuous fun g : G => (E).translate g (star
      ((E).averageAdjointableL1 μ c.operator w - (E).averageAdjointableL1 μ c.operator v)) := by
  let D := (E).averageAdjointableL1 μ c.operator w - (E).averageAdjointableL1 μ c.operator v
  have hD : Continuous fun g : G => (E).translate g D := c.continuous_translate_haarAverageDifference μ w v
  exact (continuous_star.comp hD).congr (fun g => ((E).translate_star g D).symm)

def haarRegularAverageDifference_star_has_compactAction (w v : Lp ℝ 1 μ)
    (hw : (∫ g, w g ∂μ) = 1) (hv : (∫ g, v g ∂μ) = 1) (f : HaarCrossedProduct α μ) :=
  let D := (E).averageAdjointableL1 μ c.operator w - (E).averageAdjointableL1 μ c.operator v
  have hCompact : ∀ a, (star D).val * c.representation a ∈ (E).hilbert.compactOperators :=
    c.toKasparovCycle.star_mul_representation_mem_compact D (mul_averageDifference_mem_compact c μ w v hw hv)
  c.haarRegularLocalization_has_compactAction μ (star D) hCompact
    (continuous_translate_star_haarAverageDifference c μ w v) f

end Bost.Analytic.ContinuousKasparovCycle
