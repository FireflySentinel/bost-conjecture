module

public import Bost.Almost.UnaugmentedRetractGroup
public import Bost.Almost.UnaugmentedRetractGrade
public import Bost.Almost.PairRetractCycle

@[expose] public section

noncomputable section
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open ContinuousLinearMap

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [MulAction Q V] (C : Chart V Q)
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  (hz : C.regionA s 0 p) (hq : q ≠ ∞)

local notation "hr" => C.region_of_regionA_zero hz
local notation "E" => C.augmentedPair (q := q) hz
local notation "M" => C.deRhamPair (s := s) (p := p) (q := q)
local notation "T" => C.deRhamRetract (q := q) hz
local notation "X" => C.augmentedGraphCycle hz hq
local notation "W" => C.deRhamCovariance hr hq

def deRhamCycle : BanachCycle (IsometricAction.trivial : IsometricAction ℂ Q ℂ)
    (IsometricAction.trivial : IsometricAction ℂ Q ℂ) (C.graphLength (s := s)) :=
  retractCycle X M T (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) W (fun _ => rfl)
    (C.deRhamRetract_leftIn_group hz hq) (C.deRhamRetract_leftOut_group hz hq)
    (C.deRhamRetract_rightIn_group hz hq) (C.deRhamRetract_rightOut_group hz hq)
    (C.deRhamRetract_projection_grade hz)
    (by change operatorId E-(T).projection ∈ (E).compactOperators; rw [C.deRhamRetract_complement hz]; exact (E).rankOne_mem_compact _ _)

end Bost.Lafforgue.Chart
