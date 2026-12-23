module

public import Bost.KK.Graded.TensorRepresentation
public import Bost.KK.Graded.ModuleGrading

@[expose] public noncomputable section

open ContinuousLinearMap Bost.KK.RealCStar Bost.Statement

namespace Bost.Analytic.GradedKasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κA : CoefficientGrading α} {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
  (d : GradedKasparovCycle κA κB) (c : GradedKasparovCycle κB κC)
  [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]

local notation "M" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "c₀" => c.correspondence
local notation "d₀" => d.correspondence
local notation "T" => c.correspondence.generalTensorCreation d.E.hilbert
local notation "H" => c.correspondence.tensorHilbert d.E.hilbert
local notation "E" => c.correspondence.tensorEquivariant d.E
local instance gradedTensorCarrierAdd : NormedAddCommGroup (H).V := (H).normedGroup
local instance gradedTensorCarrierSpace : NormedSpace ℂ (H).V := (H).normedSpace

omit [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)] in
theorem tensorGrade_pair (x x' : (M).V) (y y' : (N).V) :
    (N).inner (c.grading y) (c.representation ((M).inner (d.grading x) (d.grading x')) (c.grading y')) =
      κC.grade ((N).inner y (c.representation ((M).inner x x') y')) := by
  rw [d.grading_inner,← c.representation_grade,c.grading_inner]

omit [TopologicalSpace G] [Fact (IsCStar ℂ C)] in
theorem coefficientGrade_norm (b : C) : ‖κC.grade b‖=‖b‖ := by
  apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le _ _)
  have h := NonUnitalStarAlgHom.norm_apply_le κC.grade (κC.grade b)
  rwa [κC.involutive] at h

def tensorGradeMap : (H).V →L[ℂ] (H).V :=
  (c₀).tensorIsometricMap (M) d.grading.toLinearMap c.grading.toLinearMap κC.grade.toAddMonoidHom
    ((c₀).rawTensorMap_pair (M) _ _ _ (tensorGrade_pair d c)) (coefficientGrade_norm (κC:=κC))

theorem tensorGradeMap_creation (x : (M).V) (y : (N).V) :
    tensorGradeMap d c ((T) x y)=(T) (d.grading x) (c.grading y) :=
  (c₀).tensorIsometricMap_creation (M) _ _ _ _ _ x y

theorem tensorGradeMap_square (z : (H).V) : tensorGradeMap d c (tensorGradeMap d c z)=z := by
  have h : (tensorGradeMap d c).comp (tensorGradeMap d c)=ContinuousLinearMap.id ℂ (H).V := by
    apply (c₀).tensor_ext (M)
    intro x y
    change tensorGradeMap d c (tensorGradeMap d c ((T) x y))=(T) x y
    have h₁ := tensorGradeMap_creation d c x y
    have h₂ := tensorGradeMap_creation d c (d.grading x) (c.grading y)
    exact (congrArg (tensorGradeMap d c) h₁).trans (h₂.trans
      (congrArg₂ (fun u v => (T) u v) (d.grading_square x) (c.grading_square y)))
  exact DFunLike.congr_fun h z

def tensorModuleGrading [β.PreservesStar] [γ.PreservesStar] :
    GradedModuleData κC (E) where
  grading := ⟨(tensorGradeMap d c).toLinearMap,
    (c₀).tensorIsometricMap_norm (M) _ _ _ _ _⟩
  grading_square := tensorGradeMap_square d c
  grading_right x b := by
    have h : (tensorGradeMap d c).comp ((H).right b)=((H).right (κC.grade b)).comp (tensorGradeMap d c) := by
      apply (c₀).tensor_ext (M)
      intro u v
      change tensorGradeMap d c ((H).right b ((T) u v)) =
        (H).right (κC.grade b) (tensorGradeMap d c ((T) u v))
      have h₁ := (c₀).generalTensorCreation_right (M) u v b
      have h₂ := tensorGradeMap_creation d c u ((N).right b v)
      have h₃ := c.grading_right v b
      have h₄ := (c₀).generalTensorCreation_right (M) (d.grading u) (c.grading v) (κC.grade b)
      have h₅ := tensorGradeMap_creation d c u v
      exact (congrArg (tensorGradeMap d c) h₁.symm).trans (h₂.trans
        ((congrArg ((T) (d.grading u)) h₃).trans (h₄.trans
          (congrArg ((H).right (κC.grade b)) h₅.symm))))
    exact DFunLike.congr_fun h x
  grading_inner := (c₀).tensorIsometricMap_inner (M) _ _ _ _ _
  grading_equivariant g x := by
    have h : (tensorGradeMap d c).comp ((E).act g).toLinearIsometry.toContinuousLinearMap =
        ((E).act g).toLinearIsometry.toContinuousLinearMap.comp (tensorGradeMap d c) := by
      apply (c₀).tensor_ext (M)
      intro u v
      change tensorGradeMap d c ((E).act g ((T) u v)) =
        (E).act g (tensorGradeMap d c ((T) u v))
      have h₁ := (c₀).tensorEquivariant_creation d.E g u v
      have h₂ := tensorGradeMap_creation d c (d.E.act g u) (c.E.act g v)
      have h₃ := congrArg₂ (fun u v => (T) u v) (d.grading_equivariant g u)
        (c.grading_equivariant g v)
      have h₄ := (c₀).tensorEquivariant_creation d.E g (d.grading u) (c.grading v)
      have h₅ := tensorGradeMap_creation d c u v
      exact (congrArg (tensorGradeMap d c) h₁).trans (h₂.trans (h₃.trans
        (h₄.symm.trans (congrArg ((E).act g) h₅.symm))))
    exact DFunLike.congr_fun h x

end Bost.Analytic.GradedKasparovCycle
