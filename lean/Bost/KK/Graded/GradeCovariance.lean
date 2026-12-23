module

public import Bost.KK.Graded.TensorGrading
public import Bost.KK.Graded.GradingAction
public import Bost.KK.Existence.RealConjugation

@[expose] public noncomputable section

namespace Bost.Analytic

open ContinuousLinearMap

variable {G B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ G B}
    {κ : CoefficientGrading β}

namespace GradedKasparovCycle

variable {A C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra C]
    {α : IsometricAction ℂ G A} {γ : IsometricAction ℂ G C}
    {κA : CoefficientGrading α} {κC : CoefficientGrading γ}
    (d : GradedKasparovCycle κA κ) (c : GradedKasparovCycle κ κC)

variable [Fact (Bost.Statement.IsCStar ℂ B)] [Fact (Bost.Statement.IsCStar ℂ C)]
    [β.PreservesStar] [γ.PreservesStar]

local notation "H" => c.correspondence.tensorHilbert d.E.hilbert
local notation "T" => c.correspondence.generalTensorCreation d.E.hilbert
local notation "amp" => c.correspondence.tensorAmpHom d.E.hilbert

theorem tensorGradeConj_amp (S : d.E.hilbert.adjointable) :
    (d.tensorModuleGrading c).gradeConj (amp S)=amp (d.moduleGrading.gradeConj S) := by
  apply Subtype.ext
  apply c.correspondence.tensor_ext d.E.hilbert
  intro x y
  let j := d.tensorModuleGrading c
  have hj (x : d.E.hilbert.V) (y : c.E.hilbert.V) :
      j.grading (T x y)=T (d.grading x) (c.grading y) :=
    tensorGradeMap_creation d c x y
  change j.grading ((amp S).val (j.grading (T x y))) =
    (amp (d.moduleGrading.gradeConj S)).val (T x y)
  rw [hj,c.correspondence.tensorAmpHom_creation,hj,c.grading_square,
    c.correspondence.tensorAmpHom_creation]
  rfl

end GradedKasparovCycle

end Bost.Analytic
