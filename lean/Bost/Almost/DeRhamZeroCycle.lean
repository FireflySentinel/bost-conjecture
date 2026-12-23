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

namespace Bost.Lafforgue

theorem add_zero_smul_eq {M : Type*} [AddCommGroup M] [Module ℂ M] (a b : M) :
    a + (0:ℂ) • b = a := by
  rw [zero_smul,add_zero]

theorem augmented_snd_eq {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M × N → M × N)
    (A : (M × N) × (M × N)) (u v w : N) (hA : A = ((0,u),(0,v))) (hf : f (0,v) = (0,w)) :
    (A.2 + f (A.1 - f A.2)).2 = v + (f (0,u - w)).2 := by
  subst hA
  rw [hf,Prod.mk_sub_mk,sub_self]
  rfl

theorem map_sub_smul_of_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →L[ℂ] F) (y e : E) (c : ℂ) (he : f e = 0) :
    f (y - c • e) = f y := by
  rw [map_sub,map_smul,he,smul_zero,sub_zero]

namespace Chart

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

theorem deRhamCycle_zero_rightOp (x : D) : (Y).op.2 x = d x + J (d (J x)) := by
  apply C.Edom_first_injective_all hr.1 hr.2.1
  change ((T).rightOut (C.augmentedRightFredholm hz (r (0,x)))).val.1=
    (d x + J (d (J x))).val.1
  refine (C.deRhamRetract_rightOut_first hz _).trans ?_
  have hx : (r (0,x)).val=((0,x.val.1),(0,x.val.2)) :=
    (C.deRhamAugmentedRight_val hz (0,x)).trans
      (Prod.ext rfl (Prod.ext rfl (add_zero_smul_eq x.val.2 (C.oneW hr))))
  have hJ₂ : C.JAop s 0 p (0,x.val.2)=(0,j x.val.2) := by
    rw [C.JAop_zero_eq_Jop hr]
    exact Prod.ext (C.deRhamCoefficient_graph hr x.property) rfl
  change ((r (0,x)).val.2+(C.JAop s 0 p ((r (0,x)).val.1-
    C.JAop s 0 p (r (0,x)).val.2))).2 = x.val.2+j (x.val.1-j x.val.2-
    C.deRhamAugmentationCoefficient x.val.1 • C.oneW hr)
  refine (augmented_snd_eq (fun z => C.JAop s 0 p z) _ x.val.1 x.val.2 (j x.val.2) hx hJ₂).trans ?_
  refine (congrArg (fun y => x.val.2+y.2) (C.JAop_zero_eq_Jop hr (0,x.val.1-j x.val.2))).trans ?_
  exact congrArg (x.val.2+·) (map_sub_smul_of_zero j (x.val.1-j x.val.2) (C.oneW hr)
    (C.deRhamAugmentationCoefficient x.val.1) (C.deRhamHomotopyRight_one hr)).symm

end Chart

end Bost.Lafforgue
