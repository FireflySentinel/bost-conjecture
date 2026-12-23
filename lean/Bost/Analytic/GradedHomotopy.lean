module

public import Bost.Analytic.GradedKasparovCycle
public import Bost.Analytic.KasparovPathAction
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public noncomputable section

open scoped unitInterval

namespace Bost.Analytic

universe w

namespace CoefficientGrading

variable {G B J : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra B]
  [TopologicalSpace J] [CompactSpace J] {β : IsometricAction ℂ G B} (κ : CoefficientGrading β)

def sectionGrade : C(J,B) →⋆ₙₐ[ℂ] C(J,B) where
  toFun f := ⟨fun t => κ.grade (f t),
    ((κ.grade : B →ₗ[ℂ] B).mkContinuous 1 (fun b => (NonUnitalStarAlgHom.norm_apply_le κ.grade b).trans_eq (one_mul _).symm)).continuous.comp f.continuous⟩
  map_zero' := ContinuousMap.ext fun _ => map_zero κ.grade
  map_add' f h := ContinuousMap.ext fun t => map_add κ.grade (f t) (h t)
  map_mul' f h := ContinuousMap.ext fun t => map_mul κ.grade (f t) (h t)
  map_smul' r f := ContinuousMap.ext fun t => map_smul κ.grade r (f t)
  map_star' f := ContinuousMap.ext fun t => map_star κ.grade (f t)

omit [TopologicalSpace G] [CompactSpace J] in
@[simp] theorem sectionGrade_apply (f : C(J,B)) (t : J) : sectionGrade κ f t = κ.grade (f t) := rfl

def sectionGrading : CoefficientGrading (sectionAction (J := J) β) where
  grade := sectionGrade κ
  involutive f := ContinuousMap.ext fun t => κ.involutive (f t)
  equivariant g f := ContinuousMap.ext fun t => κ.equivariant g (f t)

omit [TopologicalSpace G] in
@[simp] theorem section_apply (f : C(J,B)) (t : J) : (κ.sectionGrading (J := J)).grade f t = κ.grade (f t) := rfl

omit [TopologicalSpace G] in
theorem norm_grade (b : B) : ‖κ.grade b‖ = ‖b‖ := by
  apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le _ _) _
  have h := NonUnitalStarAlgHom.norm_apply_le κ.grade (κ.grade b)
  rw [κ.involutive] at h
  exact h

end CoefficientGrading

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  {κ : CoefficientGrading α} {κB : CoefficientGrading β}

structure GradedFiberEvaluation (P : GradedKasparovCycle.{w,_,_,_} κ (κB.sectionGrading (J := I)))
    (t : I) (c : GradedKasparovCycle.{w,_,_,_} κ κB) where
  map : P.E.hilbert.V →L[ℂ] c.E.hilbert.V
  dense : DenseRange map
  right (x : P.E.hilbert.V) (b : C(I,B)) : map (P.E.hilbert.right b x) = c.E.hilbert.right (b t) (map x)
  inner (x y : P.E.hilbert.V) : c.E.hilbert.inner (map x) (map y) = P.E.hilbert.inner x y t
  action (g : G) (x : P.E.hilbert.V) : map (P.E.act g x) = c.E.act g (map x)
  grading (x : P.E.hilbert.V) : map (P.grading x) = c.grading (map x)
  representation (a : A) (x : P.E.hilbert.V) : map (P.representation a x) = c.representation a (map x)
  operator (x : P.E.hilbert.V) : map (P.operator.val x) = c.operator.val (map x)

namespace GradedFiberEvaluation

variable {P : GradedKasparovCycle.{w,_,_,_} κ (κB.sectionGrading (J := I))}
  {t : I} {c : GradedKasparovCycle.{w,_,_,_} κ κB} (e : GradedFiberEvaluation P t c)

theorem norm_sq (x : P.E.hilbert.V) : ‖e.map x‖ ^ 2 = ‖P.E.hilbert.inner x x t‖ := by
  rw [← c.E.hilbert.inner_norm,e.inner]

theorem map_eq_zero_iff (x : P.E.hilbert.V) : e.map x = 0 ↔ P.E.hilbert.inner x x t = 0 := by
  constructor
  · intro h
    apply norm_eq_zero.mp
    rw [← e.norm_sq,h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  · intro h
    have he := e.norm_sq x
    rw [h,norm_zero,pow_two] at he
    exact norm_eq_zero.mp (mul_self_eq_zero.mp he)

end GradedFiberEvaluation

structure GradedKasparovHomotopy (c d : GradedKasparovCycle.{w,_,_,_} κ κB) where
  pathCycle : GradedKasparovCycle.{w,_,_,_} κ (κB.sectionGrading (J := I))
  start : GradedFiberEvaluation pathCycle 0 c
  finish : GradedFiberEvaluation pathCycle 1 d

def GradedHomotopic (c d : GradedKasparovCycle.{w,_,_,_} κ κB) : Prop :=
  Nonempty (GradedKasparovHomotopy c d)

def GradedClassRel (c d : GradedKasparovCycle.{w,_,_,_} κ κB) : Prop :=
  Relation.EqvGen GradedHomotopic c d

def gradedKasparovHomotopySetoid (κ : CoefficientGrading α) (κB : CoefficientGrading β) :
    Setoid (GradedKasparovCycle.{w,_,_,_} κ κB) where
  r := GradedClassRel
  iseqv := ⟨Relation.EqvGen.refl,fun h => Relation.EqvGen.symm _ _ h,fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

abbrev GradedKasparovHomotopyClasses (κ : CoefficientGrading α) (κB : CoefficientGrading β) :=
  Quotient (gradedKasparovHomotopySetoid.{w,_,_,_} κ κB)

namespace GradedKasparovCycle

variable (c : GradedKasparovCycle.{w,_,_,_} κ κB)

def Degenerate : Prop :=
  (∀ a, c.operator.val * c.representation a = c.representation (κ.grade a) * c.operator.val) ∧
  (∀ a, (c.operator.val * c.operator.val - 1) * c.representation a = 0) ∧
  (∀ a, (c.operator.val - (star c.operator).val) * c.representation a = 0) ∧
  (∀ g a, (c.E.translateMap g c.operator.val - c.operator.val) * c.representation a = 0)

end GradedKasparovCycle

end Bost.Analytic
