module

public import Bost.Almost.DeRhamFieldAction
public import Bost.Almost.GraphGradeOperator
public import Bost.Almost.GradeGroup

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
def gradeTest (ω : testFormSubmodule (V := V)) : testFormSubmodule (V := V) := ⟨ω.val.grade,ω.property.grade⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem gradeTest_derivative (ω : testFormSubmodule (V := V)) :
    testFormDerivative (gradeTest ω) = -gradeTest (testFormDerivative ω) := Subtype.ext (TForm.grade_d ω.val)

theorem testGradePair (η ω : testFormSubmodule (V := V)) :
    C.testFormPairing (gradeTest η) ω = C.testFormPairing η (gradeTest ω) := by
  rw [C.testFormPairing_apply,C.testFormPairing_apply]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change Lam.bil V (C.frmT η.val.grade x) (C.frmT ω.val x) = Lam.bil V (C.frmT η.val x) (C.frmT ω.val.grade x)
    rw [C.frmT_grade,C.frmT_grade,lamGrading_bil]

theorem testPair_neg_right (u v : testFormSubmodule (V := V)) : C.testFormPairing u (-v) = -C.testFormPairing u v := by
  rw [← neg_one_smul ℂ v,map_smul,smul_eq_mul,neg_one_mul]

theorem testPair_neg_left (u v : testFormSubmodule (V := V)) : C.testFormPairing (-u) v = -C.testFormPairing u v := by
  rw [← neg_one_smul ℂ u,map_smul,LinearMap.smul_apply,smul_eq_mul,neg_one_mul]

def gradeTestDual (y : C.testDualCore) : C.testDualCore :=
  ⟨(gradeTest y.val.1,-gradeTest y.val.2),fun x => by
    have h := y.property (gradeTest x)
    change C.testFormPairing y.val.2 (gradeTest x) =
      C.testFormPairing y.val.1 (testFormDerivative (gradeTest x)) at h
    rw [gradeTest_derivative,C.testPair_neg_right] at h
    change C.testFormPairing (-gradeTest y.val.2) x = C.testFormPairing (gradeTest y.val.1) (testFormDerivative x)
    rw [C.testPair_neg_left,C.testGradePair,C.testGradePair,h,neg_neg]⟩

section Fiber

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

theorem weightedGrade_pair (y : C.wLp (-s) q) (x : C.wLp s p) :
    C.formBilinear (s := s) (p := p) (q := q) (C.weightedFormGrading (-s) q y) x =
      C.formBilinear (s := s) (p := p) (q := q) y (C.weightedFormGrading s p x) := by
  have h := C.hatGrading_pair (s := s) (p := p) (q := q) (0,y) (0,x)
  simpa only [hatGrading_apply,hatPair,neg_zero,zero_mul,zero_add,C.formBilinear_apply] using h

theorem gradedDualGraph_mem_aux {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (D : Submodule ℂ (X × X))
    (B : Y →L[ℂ] X →L[ℂ] ℂ) (U : X →L[ℂ] X) (V' : Y →L[ℂ] Y)
    (hU : ∀ x ∈ D, (U x.1,-U x.2) ∈ D) (hB : ∀ y x, B (V' y) x = B y (U x))
    (y : Y × Y) (hy : y ∈ pairingDualGraph B D) :
    (V' y.1,-V' y.2) ∈ pairingDualGraph B D := by
  intro x hx
  have h := hy _ (hU x hx)
  change B y.2 (U x.1) = B y.1 (-U x.2) at h
  change B (-V' y.2) x.1 = B (V' y.1) x.2
  rw [map_neg,neg_apply,hB,hB,h,map_neg,neg_neg]

theorem weightedGrade_dual_mem (y : C.wLp (-s) q × C.wLp (-s) q)
    (hy : y ∈ C.EdomDual (s := s) (p := p) (q := q)) :
    (C.weightedFormGrading (-s) q y.1,-C.weightedFormGrading (-s) q y.2) ∈ C.EdomDual (s := s) (p := p) (q := q) :=
  gradedDualGraph_mem_aux (C.Edom s p) (C.formBilinear (s := s) (p := p) (q := q))
    (C.weightedFormGrading s p) (C.weightedFormGrading (-s) q) C.wGrade_mem_Edom C.weightedGrade_pair y hy

abbrev deRhamRightGrade := graphGrading (C.Edom s p) (C.weightedFormGrading s p) (C.wGrade_mem_Edom (s := s) (p := p))

abbrev deRhamLeftGrade := graphGrading (C.EdomDual (s := s) (p := p) (q := q)) (C.weightedFormGrading (-s) q)
  (C.weightedGrade_dual_mem (s := s) (p := p) (q := q))

theorem weightedGrade_test (ω : testFormSubmodule (V := V)) :
    C.weightedFormGrading s p (C.testFormWeighted ω) = C.testFormWeighted (gradeTest ω) :=
  Subtype.ext (C.wGrade_frmT ω.val (C.pt_isTest_continuous ω.val ω.property) _ rfl)

theorem testFormAmbientEmb_neg (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : testFormSubmodule (V := V)) :
    C.testFormAmbientEmb s p (-ω) = -C.testFormAmbientEmb s p ω := by
  rw [← neg_one_smul ℂ ω,map_smul,neg_one_smul]

theorem deRhamRightGrade_core (ω : testFormSubmodule (V := V)) :
    C.deRhamRightGrade (s := s) (p := p) (C.testFormGraphEmb ω) = C.testFormGraphEmb (gradeTest ω) := by
  apply Subtype.ext
  refine Prod.ext (C.weightedGrade_test ω) ?_
  change -C.weightedFormGrading s p (C.testFormWeighted (testFormDerivative ω)) = C.testFormAmbientEmb s p (testFormDerivative (gradeTest ω))
  rw [C.weightedGrade_test,gradeTest_derivative,C.testFormAmbientEmb_neg]
  rfl

theorem deRhamLeftGrade_core (y : C.testDualCore) :
    C.deRhamLeftGrade (s := s) (p := p) (q := q) (C.testDualGraphEmb y) = C.testDualGraphEmb (C.gradeTestDual y) := by
  apply Subtype.ext
  refine Prod.ext (C.weightedGrade_test y.val.1) ?_
  change -C.weightedFormGrading (-s) q (C.testFormWeighted y.val.2) = C.testFormAmbientEmb (-s) q (-gradeTest y.val.2)
  rw [C.weightedGrade_test,C.testFormAmbientEmb_neg]
  rfl

theorem weightedGrade_norm_apply {t : ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (u : C.wLp t r) :
    ‖C.weightedFormGrading t r u‖ = ‖u‖ := by
  exact C.weightedFormGradeLin_norm t r u

end Fiber

theorem graphGrading_norm_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : Submodule ℂ (X × X)) (G : X →L[ℂ] X) (hG : ∀ x ∈ D, (G x.1,-G x.2) ∈ D)
    (h : ∀ x, ‖G x‖ = ‖x‖) : ‖graphGrading D G hG‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  change ‖(G x.val.1,-G x.val.2)‖ ≤ 1*‖x.val‖
  rw [Prod.norm_def,norm_neg,h,h,one_mul,Prod.norm_def]

section Field

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  (ρ σ : Z → ℝ × Ioi (0:ℝ)) (hρ : Continuous ρ) (hσ : Continuous σ)
  [∀ z, Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)] [∀ z, Fact (1 ≤ ENNReal.ofReal (σ z).2.val)]
  [∀ z, (ENNReal.ofReal (ρ z).2.val).HolderConjugate (ENNReal.ofReal (σ z).2.val)]
  (hσρ : ∀ z, (σ z).1 = -(ρ z).1)

local notation "F" => (C.deRhamFieldPair ρ σ hρ hσ hσρ)

abbrev deRhamFiberGrade (z : Z) : ((F).fiberPair z).Operator :=
  (C.deRhamLeftGrade (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val),
    C.deRhamRightGrade (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val))

omit [CompactSpace Z] [T2Space Z] in
theorem deRhamFiberGrade_norm (z : Z) : ‖C.deRhamFiberGrade ρ σ hρ hσ hσρ z‖ ≤ 1 :=
  max_le (graphGrading_norm_le_one _ _ (C.weightedGrade_dual_mem (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val)) (C.weightedGrade_norm_apply (t := -(ρ z).1) (r := ENNReal.ofReal (σ z).2.val)))
    (graphGrading_norm_le_one _ _ (C.wGrade_mem_Edom (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val)) (C.weightedGrade_norm_apply (t := (ρ z).1) (r := ENNReal.ofReal (ρ z).2.val)))

omit [CompactSpace Z] [T2Space Z] in
theorem deRhamFiberGrade_left_core (z : Z) (c : C.testDualCore) :
    (C.deRhamFiberGrade ρ σ hρ hσ hσρ z).1 ((F).L.emb z c) = (F).L.emb z (C.gradeTestDual c) :=
  C.deRhamLeftGrade_core c

omit [CompactSpace Z] [T2Space Z] in
theorem deRhamFiberGrade_right_core (z : Z) (c : testFormSubmodule (V := V)) :
    (C.deRhamFiberGrade ρ σ hρ hσ hσρ z).2 ((F).R.emb z c) = (F).R.emb z (gradeTest c) :=
  C.deRhamRightGrade_core c

def deRhamFieldGrade : (F).toBanachPair.Operator :=
  (F).operator (C.deRhamFiberGrade ρ σ hρ hσ hσρ) 1 zero_le_one
    (C.deRhamFiberGrade_norm ρ σ hρ hσ hσρ)
    (fun c _ ε hε => ⟨C.gradeTestDual c,Eventually.of_forall (fun z => by
      rwa [C.deRhamFiberGrade_left_core ρ σ hρ hσ hσρ z c,sub_self,norm_zero])⟩)
    (fun c _ ε hε => ⟨gradeTest c,Eventually.of_forall (fun z => by
      rwa [C.deRhamFiberGrade_right_core ρ σ hρ hσ hσρ z c,sub_self,norm_zero])⟩)

omit [CompactSpace Z] [T2Space Z] in
theorem deRhamFiberGrade_module (z : Z) : ((F).fiberPair z).IsModuleOperator (C.deRhamFiberGrade ρ σ hρ hσ hσρ z) := by
  constructor
  · intro a y
    change C.deRhamLeftGrade (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val) (a • y) = a • C.deRhamLeftGrade y
    exact map_smul _ a y
  · intro a x
    change C.deRhamRightGrade (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (a • x) = a • C.deRhamRightGrade x
    exact map_smul _ a x
  · intro y x
    exact C.weightedGrade_pair y.val.1 x.val.1

omit [CompactSpace Z] [T2Space Z] in
theorem deRhamFiberGrade_square (z : Z) :
    (C.deRhamFiberGrade ρ σ hρ hσ hσρ z).1*(C.deRhamFiberGrade ρ σ hρ hσ hσρ z).1 = 1 ∧
      (C.deRhamFiberGrade ρ σ hρ hσ hσρ z).2*(C.deRhamFiberGrade ρ σ hρ hσ hσρ z).2 = 1 :=
  ⟨graphGrading_square _ _ (C.weightedGrade_dual_mem (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val)) C.weightedFormGrading_square,
    graphGrading_square _ _ (C.wGrade_mem_Edom (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val)) C.weightedFormGrading_square⟩

end Field

end Bost.Lafforgue.Chart
