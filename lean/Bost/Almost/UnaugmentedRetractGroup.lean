module

public import Bost.Almost.UnaugmentedRetract

@[expose] public section

noncomputable section
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open ContinuousLinearMap

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  (hz : C.regionA s 0 p)

local notation "hr" => C.region_of_regionA_zero hz
local notation "E" => C.augmentedPair (q := q) hz
local notation "M" => C.deRhamPair (s := s) (p := p) (q := q)
local notation "B" => C.formBilinear (s := s) (p := p) (q := q)
local notation "l" => C.deRhamAugmentedLeftEquiv (q := q) hr
local notation "r" => C.deRhamAugmentedRightEquiv hr

local notation "T" => C.deRhamRetract (q := q) hz

variable (hq : q ≠ ∞)
local notation "U" => WeightedPairedCovariance.group (C.augmentedCovariance hz hq)
local notation "W" => WeightedPairedCovariance.group (C.deRhamCovariance hr hq)

theorem chartAct_oneW (g : Q) : C.chartAct s p g (C.oneW hr) = C.oneW hr := by
  apply Subtype.ext
  exact C.actAmb_oneAmb g

theorem deRhamAugmentedLeft_group (g : Q) (y : ℂ × C.EdomDual (s := s) (p := p) (q := q)) :
    l (y.1,(C.deRhamLeftAction hr hq).action g y.2) = (C.leftGraphWeightedAction hr hq).action g (l y) := by
  apply Subtype.ext
  let v := (C.deRhamLeftAction hr hq).action g y.2
  have h₁ := C.deRhamAugmentedLeft_val (q := q) hz (y.1,v)
  have h₂ := C.deRhamAugmentedLeft_val (q := q) hz y
  change (l (y.1,v)).val = (C.hatFormAct (-s) q g (l y).val.1,C.hatFormAct (-s) q g (l y).val.2)
  calc
    _ = ((y.1,v.val.1),(B v.val.1 (C.oneW hr),v.val.2)) := h₁
    _ = (C.hatFormAct (-s) q g (y.1,y.2.val.1),C.hatFormAct (-s) q g (B y.2.val.1 (C.oneW hr),y.2.val.2)) := by
      change ((y.1,C.chartAct (-s) q g y.2.val.1),(B (C.chartAct (-s) q g y.2.val.1) (C.oneW hr),C.chartAct (-s) q g y.2.val.2)) =
        ((y.1,C.chartAct (-s) q g y.2.val.1),(B y.2.val.1 (C.oneW hr),C.chartAct (-s) q g y.2.val.2))
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · exact (C.formBilinear_act (p := p) (q := q) g y.2.val.1 (C.oneW hr)).trans
            (congrArg (B y.2.val.1) (C.chartAct_oneW hz g⁻¹))
        · rfl
    _ = _ := (congrArg (fun w => (C.hatFormAct (-s) q g w.1,C.hatFormAct (-s) q g w.2)) h₂).symm

theorem deRhamAugmentedRight_group (g : Q) (x : ℂ × C.Edom s p) :
    r (x.1,(C.deRhamRightAction hr).action g x.2) = (C.rightGraphWeightedAction hr).action g (r x) := by
  apply Subtype.ext
  let v := (C.deRhamRightAction hr).action g x.2
  have h₁ := C.deRhamAugmentedRight_val hz (x.1,v)
  have h₂ := C.deRhamAugmentedRight_val hz x
  change (r (x.1,v)).val = (C.hatFormAct s p g (r x).val.1,C.hatFormAct s p g (r x).val.2)
  calc
    _ = ((x.1,v.val.1),(0,v.val.2+x.1 • C.oneW hr)) := h₁
    _ = (C.hatFormAct s p g (x.1,x.2.val.1),C.hatFormAct s p g (0,x.2.val.2+x.1 • C.oneW hr)) := by
      change ((x.1,C.chartAct s p g x.2.val.1),(0,C.chartAct s p g x.2.val.2+x.1 • C.oneW hr)) =
        ((x.1,C.chartAct s p g x.2.val.1),(0,C.chartAct s p g (x.2.val.2+x.1 • C.oneW hr)))
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · exact ((map_add (C.chartAct s p g) x.2.val.2 (x.1 • C.oneW hr)).trans
            (congrArg (C.chartAct s p g x.2.val.2 + ·) ((map_smul (C.chartAct s p g) x.1 (C.oneW hr)).trans
              (congrArg (x.1 • ·) (C.chartAct_oneW hz g))))).symm
    _ = _ := (congrArg (fun w => (C.hatFormAct s p g w.1,C.hatFormAct s p g w.2)) h₂).symm

theorem deRhamRetract_leftIn_group (g : Q) (y : (M).Left) :
    (T).leftIn ((W).leftAction.action g y) = (U).leftAction.action g ((T).leftIn y) :=
  @scalarSplit_leftIn_intertwine E M l r (C.deRhamAugmented_pair hz)
    ((U).leftAction.action g) ((W).leftAction.action g) (C.deRhamAugmentedLeft_group hz hq g) y

theorem deRhamRetract_rightIn_group (g : Q) (x : (M).Right) :
    (T).rightIn ((W).rightAction.action g x) = (U).rightAction.action g ((T).rightIn x) :=
  @scalarSplit_rightIn_intertwine E M l r (C.deRhamAugmented_pair hz)
    ((U).rightAction.action g) ((W).rightAction.action g) (C.deRhamAugmentedRight_group hz g) x

theorem deRhamRetract_leftOut_group (g : Q) (y : (E).Left) :
    (T).leftOut ((U).leftAction.action g y) = (W).leftAction.action g ((T).leftOut y) :=
  @scalarSplit_leftOut_intertwine E M l r (C.deRhamAugmented_pair hz)
    ((U).leftAction.action g) ((W).leftAction.action g) (C.deRhamAugmentedLeft_group hz hq g) y

theorem deRhamRetract_rightOut_group (g : Q) (x : (E).Right) :
    (T).rightOut ((U).rightAction.action g x) = (W).rightAction.action g ((T).rightOut x) :=
  @scalarSplit_rightOut_intertwine E M l r (C.deRhamAugmented_pair hz)
    ((U).rightAction.action g) ((W).rightAction.action g) (C.deRhamAugmentedRight_group hz g) x

end Bost.Lafforgue.Chart
