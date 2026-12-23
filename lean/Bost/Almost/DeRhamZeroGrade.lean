module

public import Bost.Almost.DeRhamZeroRetract
public import Bost.Almost.DeRhamCorrectedContraction
public import Bost.Almost.DeRhamFieldCorrected
public import Bost.Almost.DeRhamGraphRegularization
public import Bost.Almost.GraphLengthChange
public import Bost.Almost.UnaugmentedUnit

@[expose] public noncomputable section

open ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "X" => C.wLp s p
local notation "D" => C.Edom s p
local notation "d" => C.deRhamRightGraphDifferential (s := s) (p := p)
local notation "j" => C.deRhamHomotopyRight (s := s) (p := p)


variable [Fact (1 ≤ q)] [p.HolderConjugate q] (hz : C.regionA s 0 p)

local notation "hr" => C.region_of_regionA_zero hz
local notation "r" => C.deRhamAugmentedRightEquiv hr
local notation "M" => C.deRhamPair (s := s) (p := p) (q := q)
local notation "T" => C.deRhamRetract (q := q) hz
local notation "J" => C.deRhamRightContraction hr

variable [IsTopologicalGroup Q] (hq : q ≠ ∞)

local notation "Y" => C.deRhamCycle hz hq

theorem deRhamCycle_zero_rightGrade : (Y).grading.2=C.deRhamRightGrade := by
  apply ContinuousLinearMap.ext
  intro x
  apply C.Edom_first_injective_all hr.1 hr.2.1
  change ((T).rightOut (C.augmentedRightGrade hz (r (0,x)))).val.1 =
    C.weightedFormGrading s p x.val.1
  rw [C.deRhamRetract_rightOut_first hz]
  change (C.hatGrading s p (r (0,x)).val.1).2=C.weightedFormGrading s p x.val.1
  rw [C.deRhamAugmentedRight_val hz, C.hatGrading_apply]

include hz in
omit [IsTopologicalGroup Q] in
theorem deRhamZero_leftOp_eq (S U : (M).Operator) (hS : (M).IsModuleOperator S)
    (hU : (M).IsModuleOperator U) (h : S.2=U.2) : S.1=U.1 := by
  apply ContinuousLinearMap.ext
  intro y
  apply sub_eq_zero.mp
  apply C.plainGraph_pair_left_separates hr.1 hr.2.1
  intro x
  change (M).pairing (S.1 y-U.1 y) x=0
  rw [map_sub]
  change (M).pairing (S.1 y) x - (M).pairing (U.1 y) x = 0
  have h₁ := hS.pairing y x
  have h₂ := hU.pairing y x
  rw [h] at h₁
  exact sub_eq_zero.mpr (h₁.trans h₂.symm)

end Bost.Lafforgue.Chart
