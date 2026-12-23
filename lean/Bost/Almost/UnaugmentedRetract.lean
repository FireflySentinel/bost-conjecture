module

public import Bost.Almost.UnaugmentedCovariance
public import Bost.Almost.PairScalarSplit
public import Bost.Almost.AugmentedCycle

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

theorem submoduleCLEq_val {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {D F : Submodule ℂ X} (h : D = F) (x : D) :
    (submoduleCLEq h x).val = x.val := by subst F; rfl

theorem deRhamAugmentedLeft_val (y : ℂ × C.EdomDual (s := s) (p := p) (q := q)) :
    (l y).val = ((y.1,y.2.val.1),(B y.2.val.1 (C.oneW hr),y.2.val.2)) := by
  change (submoduleCLEq (C.EhatLA_scalarAugmentLeft hr).symm ((scalarAugmentLeftEquiv B (C.Edom s p) (C.oneW hr)) y)).val = _
  rw [submoduleCLEq_val]
  rfl

theorem deRhamAugmentedRight_val (x : ℂ × C.Edom s p) :
    (r x).val = ((x.1,x.2.val.1),(0,x.2.val.2+x.1 • C.oneW hr)) := by
  change (submoduleCLEq (C.EhatA_scalarAugmentRight hr).symm ((scalarAugmentRightEquiv (C.Edom s p) (C.oneW hr)) x)).val = _
  rw [submoduleCLEq_val]
  rfl

theorem deRhamAugmented_pair (y : ℂ × C.EdomDual (s := s) (p := p) (q := q)) (x : ℂ × C.Edom s p) :
    (E).pairing (l y) (r x) = (1/2 : ℂ)*(y.1*x.1+(M).pairing y.2 x.2) := by
  change C.augmentedPairing (q := q) (l y) (r x) = _
  rw [C.augmentedPairing_apply]
  have h₁ := congrArg Prod.fst (C.deRhamAugmentedLeft_val hz y)
  have h₂ := congrArg Prod.fst (C.deRhamAugmentedRight_val hz x)
  have he := congrArg₂ (C.hatPair (s := s) (p := p) (q := q)) h₁ h₂
  refine (congrArg ((1/2 : ℂ)*·) he).trans ?_
  change (1/2 : ℂ)*C.hatPair (y.1,y.2.val.1) (x.1,x.2.val.1) = (1/2 : ℂ)*(y.1*x.1+B y.2.val.1 x.2.val.1)
  exact congrArg ((1/2 : ℂ)*·) (C.scalarAugmentedPairing_eq (y.1,y.2.val.1) (x.1,x.2.val.1)).symm

include hz in
theorem deRhamAugmentedRight_scalar (x : ℂ × C.Edom s p) : (r x).val.1.1 = x.1 := by rw [C.deRhamAugmentedRight_val hz]

include hz in
theorem deRhamAugmentedLeft_scalar (y : ℂ × C.EdomDual (s := s) (p := p) (q := q)) : (l y).val.1.1 = y.1 := by rw [C.deRhamAugmentedLeft_val hz]

def deRhamRetract : ScalarPairRetract E M := @scalarSplitRetract E M l r (C.deRhamAugmented_pair hz)

local notation "T" => C.deRhamRetract (q := q) hz

theorem deRhamRetract_projection_left (y : ℂ × (M).Left) : (T).projection.1 (l y) = l (0,y.2) :=
  @scalarSplit_projection_left E M l r (C.deRhamAugmented_pair hz) y

theorem deRhamRetract_projection_right (x : ℂ × (M).Right) : (T).projection.2 (r x) = r (0,x.2) :=
  @scalarSplit_projection_right E M l r (C.deRhamAugmented_pair hz) x

theorem deRhamRetract_complement : operatorId E-(T).projection = (E).rankOne (r (1,0)) (l (2,0)) :=
  @scalarSplit_complement E M l r (C.deRhamAugmented_pair hz) (fun _ _ => rfl) (fun _ _ => rfl)

end Bost.Lafforgue.Chart
