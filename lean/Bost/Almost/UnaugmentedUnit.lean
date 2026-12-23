module

public import Bost.Almost.UnaugmentedCycle
public import Bost.Almost.AugmentedNull
public import Bost.Almost.ScalarSplitCycle
public import Bost.Almost.TensorUnit
public import Bost.Lafforgue.Homotopy.Group

@[expose] public section

noncomputable section
open scoped ENNReal unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open ContinuousLinearMap

namespace Bost.Lafforgue.Chart

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [MulAction Q V] (C : Chart V Q)
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  (hz : C.regionA s 0 p) (hq : q ≠ ∞)

local notation "hr" => C.region_of_regionA_zero hz
local notation "EA" => C.augmentedPair (q := q) hz
local notation "M" => C.deRhamPair (s := s) (p := p) (q := q)
local notation "T" => C.deRhamRetract (q := q) hz
local notation "P" => ScalarPairRetract.projection T
local notation "X" => C.augmentedGraphCycle hz hq
local notation "Y" => C.deRhamCycle hz hq
local notation "W" => C.deRhamCovariance hr hq
local notation "l" => C.deRhamAugmentedLeftEquiv (q := q) hr
local notation "r" => C.deRhamAugmentedRightEquiv hr
local notation "F" => C.augmentedOperator (q := q) hz
local notation "Γ" => C.augmentedGrade (q := q) hz
local notation "A" => WeightedPairedCovariance.group (C.augmentedCovariance hz hq)
local notation "U" => scalarBanachUnit (C.graphLength (s := s))

omit [IsTopologicalGroup Q] in
theorem deRhamProjection_group (g : Q) : (A).translate g P = P := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro y
    change (A).leftAction.action g ((T).leftIn ((T).leftOut ((A).leftAction.action g⁻¹ y))) = (T).leftIn ((T).leftOut y)
    rw [C.deRhamRetract_leftOut_group hz hq,← C.deRhamRetract_leftIn_group hz hq,act_act_inv]
  · intro x
    change (A).rightAction.action g ((T).rightIn ((T).rightOut ((A).rightAction.action g⁻¹ x))) = (T).rightIn ((T).rightOut x)
    rw [C.deRhamRetract_rightOut_group hz hq,← C.deRhamRetract_rightIn_group hz hq,act_act_inv]

def splitAugmentedPath : (X).OpPath := projectionPerturb_path X (fun _ _ => rfl) (fun _ _ => rfl) P
  ((T).projection_module (fun _ _ => rfl) (fun _ _ => rfl)) (C.deRhamRetract_projection_grade hz).symm
  (C.deRhamProjection_group hz hq) (by change operatorId EA-P ∈ (EA).compactOperators; rw [C.deRhamRetract_complement hz]; exact (EA).rankOne_mem_compact _ _)

local notation "J" => C.splitAugmentedPath hz hq
local notation "Z" => BanachCycle.OpPath.fiber J (1:I)
local notation "S" => BanachCycle.sum (BanachCycle.neg U) Y

theorem splitAugmentedCycle_op : (J).op (1:I) = composeOperator (E := EA) P (composeOperator (E := EA) F P) := by
  change F+(((1:I):ℝ):ℂ) • (composeOperator P (composeOperator F P)-F) = _
  rw [Set.Icc.coe_one,Complex.ofReal_one,one_smul,add_sub_cancel]

def splitAugmentedIso : (S).Iso Z := by
  exact scalarSplit_cycleIso X Y l r (C.deRhamAugmented_pair hz)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (C.deRhamAugmentedLeft_group hz hq) (C.deRhamAugmentedRight_group hz)
    (C.augmentedScalar_grade_left hz 2) (C.augmentedScalar_grade_right hz 1)
    rfl rfl (C.deRhamRetract_projection_grade hz)
    ((J).op (1:I)) ((J).module (1:I)) ((J).odd (1:I)) ((J).defects (1:I)) ((J).square (1:I))
    (C.splitAugmentedCycle_op hz hq)

theorem splitAugmented_toKK : (Z).toKK = (X).toKK :=
  projectionPerturb_cycle_toKK X (fun _ _ => rfl) (fun _ _ => rfl) P
    ((T).projection_module (fun _ _ => rfl) (fun _ _ => rfl)) (C.deRhamRetract_projection_grade hz).symm
    (C.deRhamProjection_group hz hq) (by change operatorId EA-P ∈ (EA).compactOperators; rw [C.deRhamRetract_complement hz]; exact (EA).rankOne_mem_compact _ _)

theorem deRhamCycle_unit : (Y).toKK = (U).toKK := by
  have h₁ := BanachCycle.toKK_eq_of_iso (C.splitAugmentedIso hz hq)
  have h := h₁.trans ((C.splitAugmented_toKK hz hq).trans (C.augmentedGraphCycle_zero hz hq))
  change -(U).toKK+(Y).toKK=0 at h
  exact (neg_add_eq_zero.mp h).symm

end Bost.Lafforgue.Chart
