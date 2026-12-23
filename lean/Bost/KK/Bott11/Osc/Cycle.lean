module

public import Bost.KK.Bott11.Osc.Operator
public import Bost.KK.BottScalarPhase
public import Bost.KK.BottScalarPerturbation

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.KK.Bott11.Osc

open Analytic Statement Criterion.Universal BottScalarCycle

universe u v

theorem star_eq_of_inner (T : HZ →L[ℝ] HZ) (h : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) :
    star T = T := by
  rw [star_eq_adjoint, eq_comm, eq_adjoint_iff]
  exact h

theorem operator_compactSquare : IsCompactOperator (operator * operator - 1 : HZ →L[ℝ] HZ) := by
  have h : (operator * operator - 1 : HZ →L[ℝ] HZ) = -resolvent 1 zero_lt_one := by
    rw [← operator_defect, neg_sub]
  rw [h]
  exact (resolvent_compact 1 zero_lt_one).neg

theorem phase_compactSquare : IsCompactOperator (phase * phase - 1 : HZ →L[ℝ] HZ) := by
  have h : (phase * phase - 1 : HZ →L[ℝ] HZ) = -InnerProductSpace.rankOne ℝ vacuum vacuum := by
    rw [phase_square]
    abel
  rw [h, InnerProductSpace.rankOne_def']
  exact ((isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ vacuum)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℝ vacuum)).neg

def operatorData : FredholmData (𝕜 := ℝ) HZ where
  grading := grading
  operator := operator
  grading_star := star_eq_of_inner _ grading_selfAdjoint
  grading_square := grading_square
  operator_star := star_eq_of_inner _ (ladder_selfAdjoint boundedProfile)
  operator_odd := ladder_odd boundedProfile
  compact_square := operator_compactSquare

def phaseData : FredholmData (𝕜 := ℝ) HZ where
  grading := grading
  operator := phase
  grading_star := star_eq_of_inner _ grading_selfAdjoint
  grading_square := grading_square
  operator_star := star_eq_of_inner _ (ladder_selfAdjoint phaseProfile)
  operator_odd := ladder_odd phaseProfile
  compact_square := phase_compactSquare

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

abbrev oscillatorCycle : X.Cycle X :=
  BottScalarCycle.cycle X HZ vacuum norm_vacuum operatorData

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem oscillator_class : cls (oscillatorCycle X) = 𝟙 X :=
  (scalarPerturbation_class X HZ vacuum norm_vacuum operatorData phaseData rfl
    phase_difference_compact).trans
    (phase_class X HZ vacuum norm_vacuum phaseData grading_vacuum (ladder_vacuum phaseProfile)
      phase_square)

end Bost.KK.Bott11.Osc
