module

public import Bost.KK.Graded.ModuleGrading
public import Bost.Analytic.ClosedStarIdealQuotientMap

@[expose] public noncomputable section

namespace Bost.Analytic

open ContinuousLinearMap

variable {G B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ G B}
    {κ : CoefficientGrading β} {E : EquivariantHilbertModule β}
    (j : GradedModuleData κ E)

namespace GradedModuleData

omit [TopologicalSpace G] in
theorem gradeConjHom_continuous : Continuous j.gradeConjHom :=
  AddMonoidHomClass.continuous_of_bound j.gradeConjHom 1
    (fun S => (NonUnitalStarAlgHom.norm_apply_le j.gradeConjHom S).trans_eq (one_mul _).symm)

omit [TopologicalSpace G] in
theorem gradeConjHom_involutive : Function.Involutive j.gradeConjHom :=
  j.gradeConj_square

omit [TopologicalSpace G] in
theorem gradeConj_translate (g : G) (S : E.hilbert.adjointable) :
    E.translate g (j.gradeConj S)=j.gradeConj (E.translate g S) := by
  apply Subtype.ext
  ext x
  change E.act g (j.grading (S.val (j.grading (E.act g⁻¹ x)))) =
    j.grading (E.act g (S.val (E.act g⁻¹ (j.grading x))))
  rw [j.grading_equivariant g⁻¹ x,← j.grading_equivariant]

def calkinGrade : E.hilbert.compactClosedStarIdeal.Quotient →⋆ₐ[ℂ]
    E.hilbert.compactClosedStarIdeal.Quotient :=
  E.hilbert.compactClosedStarIdeal.mapQuotient E.hilbert.compactClosedStarIdeal
    j.gradeConjHom (fun S hS => (E.hilbert.mem_compactIdeal _).mpr
      (j.gradeConj_mem_compact S ((E.hilbert.mem_compactIdeal _).mp hS)))

omit [TopologicalSpace G] in
theorem grade_action_of_eigen (S : E.hilbert.adjointable) (s : ℂ)
    (hS : j.gradeConj S=s • S) (x : E.hilbert.V) :
    j.grading (S.val x)=s • S.val (j.grading x) := by
  have h := congrArg (fun U : E.hilbert.adjointable => U.val (j.grading x)) hS
  change j.grading (S.val (j.grading (j.grading x)))=s • S.val (j.grading x) at h
  rwa [j.grading_square] at h

end GradedModuleData

namespace GradedKasparovCycle

variable {A : Type*} [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} {κA : CoefficientGrading α}
    (d : GradedKasparovCycle κA κ)

theorem gradeConj_repAdj (a : A) :
    d.moduleGrading.gradeConj (d.correspondence.repAdj a)=
      d.correspondence.repAdj (κA.grade a) := by
  apply Subtype.ext
  ext x
  change d.grading (d.representation a (d.grading x))=
    d.representation (κA.grade a) x
  rw [d.representation_grade,d.grading_square]

theorem gradeConj_operator : d.moduleGrading.gradeConj d.operator=-d.operator := by
  apply Subtype.ext
  ext x
  change d.grading (d.operator.val (d.grading x))= -d.operator.val x
  rw [d.operator_odd,d.grading_square]

local notation "D" => d.E.hilbert.adjointable
local notation "K" => d.E.hilbert.compactOperators

def GradedAdmissibleOperator (T : D) : Prop :=
  (∀ x, d.grading (T.val x) = -T.val (d.grading x)) ∧
  (∀ a, T.val*d.representation a-d.representation (κA.grade a)*T.val ∈ K) ∧
  (∀ a, (T.val*T.val-1)*d.representation a ∈ K) ∧
  (∀ a, (T.val-(star T).val)*d.representation a ∈ K) ∧
  (∀ g a, (d.E.translateMap g T.val-T.val)*d.representation a∈K)

theorem gradedOperator_admissible : d.GradedAdmissibleOperator d.operator :=
  ⟨d.operator_odd,d.compact_commutator,d.compact_square,d.compact_adjoint,d.compact_equivariance⟩

def gradedWithOperator (T : D) (hT : d.GradedAdmissibleOperator T)
    (hC : ∀ a, Continuous fun g : G => (d.E.translateMap g T.val-T.val)*d.representation a) :
    GradedKasparovCycle κA κ :=
  { d with
    operator := T
    operator_odd := hT.1
    compact_commutator := hT.2.1
    compact_square := hT.2.2.1
    compact_adjoint := hT.2.2.2.1
    compact_equivariance := hT.2.2.2.2
    continuous_equivariance_defect := hC }

theorem gradedWithOperator_eq (T : D) (hT : d.GradedAdmissibleOperator T)
    (hC : ∀ a, Continuous fun g : G => (d.E.translateMap g T.val-T.val)*d.representation a)
    (h : T=d.operator) : d.gradedWithOperator T hT hC=d := by
  subst T
  rfl

end GradedKasparovCycle

end Bost.Analytic
