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

local notation "Γ" => C.augmentedGrade (q := q) hz

theorem augmentedScalar_grade_left (a : ℂ) : (Γ).1 (l (a,0)) = -l (a,0) := by
  apply Subtype.ext
  have h := C.deRhamAugmentedLeft_val (q := q) hz (a,0)
  have h₀ : (l (a,0)).val = ((a,0),(0,0)) := h.trans (by
    change ((a,0),(B 0 (C.oneW hr),0)) = _
    rw [map_zero,zero_apply])
  let A := fun w : (ℂ × C.wLp (-s) q) × (ℂ × C.wLp (-s) q) => (C.hatGrading (-s) q w.1,-C.hatGrading (-s) q w.2)
  change A (l (a,0)).val = -(l (a,0)).val
  calc
    _ = A ((a,0),(0,0)) := congrArg A h₀
    _ = -((a,0),(0,0)) := by
      dsimp only [A]
      rw [C.hatGrading_apply,C.hatGrading_apply]
      simp
    _ = _ := congrArg Neg.neg h₀.symm

theorem augmentedScalar_grade_right (a : ℂ) : (Γ).2 (r (a,0)) = -r (a,0) := by
  apply Subtype.ext
  have h := C.deRhamAugmentedRight_val hz (a,0)
  have h₀ : (r (a,0)).val = ((a,0),(0,a • C.oneW hr)) := h.trans (by change ((a,0),(0,0+a • C.oneW hr)) = _; rw [zero_add])
  let A := fun w : (ℂ × C.wLp s p) × (ℂ × C.wLp s p) => (C.hatGrading s p w.1,-C.hatGrading s p w.2)
  change A (r (a,0)).val = -(r (a,0)).val
  calc
    _ = A ((a,0),(0,a • C.oneW hr)) := congrArg A h₀
    _ = -((a,0),(0,a • C.oneW hr)) := by
      dsimp only [A]
      rw [C.hatGrading_apply,C.hatGrading_apply,map_zero,map_smul,C.wGrade_oneW hr]
      apply Prod.ext
      · exact Prod.ext rfl (neg_zero : -(0 : C.wLp s p) = 0).symm
      · apply Prod.ext
        · simp
        · rfl
    _ = _ := congrArg Neg.neg h₀.symm

theorem deRhamRetract_projection_grade : composeOperator (T).projection Γ = composeOperator Γ (T).projection :=
  @scalarSplit_projection_commute E M l r (C.deRhamAugmented_pair hz) (fun _ _ => rfl) (fun _ _ => rfl)
    Γ (C.augmentedGrade_module hz) (C.augmentedScalar_grade_left hz 2) (C.augmentedScalar_grade_right hz 1)

end Bost.Lafforgue.Chart
