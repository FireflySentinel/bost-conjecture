module

public import Bost.KK.BottScalarPhase
public import Bost.KK.BottScalarPerturbation
public import Bost.KK.BottOscillatorPhaseActual
public import Bost.KK.BottDirac.SpinorUnit

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.KK.BottScalarCycle

open BottOscillator

universe u v

variable (𝕜 : Type) [RCLike 𝕜]


theorem actualGrading_star : star (actualGrading 𝕜) = actualGrading 𝕜 := by
  rw [star_eq_adjoint,eq_comm,eq_adjoint_iff]
  exact actualGrading_selfAdjoint 𝕜

def actualTransformData : FredholmData (𝕜 := 𝕜) (ActualSpace 𝕜) where
  grading := actualGrading 𝕜
  operator := actualTransform 𝕜
  grading_star := actualGrading_star 𝕜
  grading_square := actualGrading_square 𝕜
  operator_star := by
    rw [star_eq_adjoint,eq_comm,eq_adjoint_iff]
    exact actualTransform_selfAdjoint 𝕜
  operator_odd := actualTransform_odd 𝕜
  compact_square := by
    have h : IsCompactOperator (-(1-actualTransform 𝕜*actualTransform 𝕜) : ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜) :=
      (actualTransform_defect_compact 𝕜).neg
    rw [neg_sub] at h
    exact h

theorem actualPhase_compactSquare : IsCompactOperator
    (actualPhase 𝕜 * actualPhase 𝕜 - 1 : ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜) := by
  rw [actualPhase_square]
  rw [show 1 - InnerProductSpace.rankOne 𝕜 (actualVacuum 𝕜) (actualVacuum 𝕜) - 1 =
    -InnerProductSpace.rankOne 𝕜 (actualVacuum 𝕜) (actualVacuum 𝕜) by abel]
  rw [InnerProductSpace.rankOne_def']
  exact ((isCompactOperator_of_locallyCompactSpace_dom (innerSL 𝕜 (actualVacuum 𝕜))).clm_comp
    (ContinuousLinearMap.toSpanSingleton 𝕜 (actualVacuum 𝕜))).neg

def actualPhaseData : FredholmData (𝕜 := 𝕜) (ActualSpace 𝕜) where
  grading := actualGrading 𝕜
  operator := actualPhase 𝕜
  grading_star := actualGrading_star 𝕜
  grading_square := actualGrading_square 𝕜
  operator_star := by
    rw [star_eq_adjoint,eq_comm,eq_adjoint_iff]
    exact actualPhase_selfAdjoint 𝕜
  operator_odd := actualPhase_odd 𝕜
  compact_square := actualPhase_compactSquare 𝕜

variable {𝕜} {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} 𝕜 G)

abbrev oscillatorCycle : X.Cycle X :=
  cycle X (ActualSpace 𝕜) (actualVacuum 𝕜) (actualVacuum_norm 𝕜) (actualTransformData 𝕜)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem actualPhase_class :
    cls (cycle X (ActualSpace 𝕜) (actualVacuum 𝕜) (actualVacuum_norm 𝕜) (actualPhaseData 𝕜)) = 𝟙 X :=
  phase_class X (ActualSpace 𝕜) (actualVacuum 𝕜) (actualVacuum_norm 𝕜)
    (actualPhaseData 𝕜) (actualVacuum_even 𝕜) (actualPhase_vacuum 𝕜) (actualPhase_square 𝕜)

theorem actualTransform_class : cls (oscillatorCycle X) = 𝟙 X :=
  (scalarPerturbation_class X (ActualSpace 𝕜) (actualVacuum 𝕜) (actualVacuum_norm 𝕜)
    (actualTransformData 𝕜) (actualPhaseData 𝕜) rfl (actualPhaseDifference_compact 𝕜)).trans
    (actualPhase_class X)

end Bost.KK.BottScalarCycle
