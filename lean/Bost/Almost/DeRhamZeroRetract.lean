module

public import Bost.Almost.DeRhamZeroCorrection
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

theorem deRhamRetract_rightOut_first (x : C.EhatA s 0 p) :
    ((T).rightOut x).val.1=x.val.1.2 := by
  obtain ⟨v,rfl⟩ := (r).surjective x
  change (((r).symm (r v)).2).val.1=(r v).val.1.2
  rw [(r).symm_apply_apply]
  exact (congrArg (fun v : (ℂ × X) × (ℂ × X) => v.1.2)
    (C.deRhamAugmentedRight_val hz v)).symm

end Bost.Lafforgue.Chart
