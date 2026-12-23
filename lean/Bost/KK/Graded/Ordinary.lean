module

public import Bost.KK.Graded.ModuleGrading

@[expose] public noncomputable section

namespace Bost.Analytic

namespace GradedModuleData

variable {G C : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra C]
  {γ : IsometricAction ℂ G C} {E : EquivariantHilbertModule γ}

def trivialAdjointable (j : GradedModuleData (CoefficientGrading.trivial γ) E) :
    E.hilbert.adjointable :=
  ⟨j.grading.toContinuousLinearMap,j.grading.toContinuousLinearMap,fun x y => by
    change E.hilbert.inner (j.grading x) y=E.hilbert.inner x (j.grading y)
    have h := j.grading_inner x (j.grading y)
    rw [j.grading_square] at h
    exact h⟩

omit [TopologicalSpace G] in
theorem trivialAdjointable_star (j : GradedModuleData (CoefficientGrading.trivial γ) E) :
    star j.trivialAdjointable=j.trivialAdjointable := by
  apply Subtype.ext
  refine (E.hilbert.isAdjoint_star _).unique ?_
  intro x y
  change E.hilbert.inner (j.grading x) y=E.hilbert.inner x (j.grading y)
  have h := j.grading_inner x (j.grading y)
  rw [j.grading_square] at h
  exact h

end GradedModuleData

namespace GradedKasparovCycle

variable {G A C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra C]
  {α : IsometricAction ℂ G A} {γ : IsometricAction ℂ G C}
  (z : GradedKasparovCycle (CoefficientGrading.trivial α) (CoefficientGrading.trivial γ))

local notation "J" => z.moduleGrading.trivialAdjointable

def toContinuousKasparovCycle : ContinuousKasparovCycle α γ where
  E := z.E
  countablyGenerated := z.countablyGenerated
  grading := J
  grading_star := z.moduleGrading.trivialAdjointable_star
  grading_square := by
    apply Subtype.ext
    ext x
    exact z.grading_square x
  grading_equivariant g := by
    apply Subtype.ext
    ext x
    change z.E.act g (z.grading (z.E.act g⁻¹ x))=z.grading x
    rw [← z.grading_equivariant,z.E.act_inv]
  representation := z.representation
  representation_star := z.representation_star
  representation_bound := z.representation_bound
  representation_even a := ContinuousLinearMap.ext (z.representation_grade a)
  representation_equivariant := z.representation_equivariant
  operator := z.operator
  operator_odd := Subtype.ext (ContinuousLinearMap.ext z.operator_odd)
  compact_commutator := z.compact_commutator
  compact_square := z.compact_square
  compact_adjoint := z.compact_adjoint
  compact_equivariance := z.compact_equivariance
  continuous_domain := z.continuous_domain
  continuous_codomain := z.continuous_codomain
  continuous_module := z.continuous_module
  continuous_equivariance_defect := z.continuous_equivariance_defect

end GradedKasparovCycle

end Bost.Analytic
