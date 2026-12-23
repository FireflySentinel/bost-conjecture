module

public import Bost.KK.Graded.ModuleGrading
public import Bost.KK.Fiber.KasparovCycle
public import Bost.KK.External.TensorContinuity
public import Bost.KK.External.GradedQuotientTransport

@[expose] public noncomputable section

seal Bost.KK.Fiber.PreHilbert.toModule

open scoped unitInterval

namespace Bost.Analytic.GradedKasparovCycle

open Bost.KK.Fiber Bost.Statement ContinuousLinearMap

section

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*}
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  (H : HilbertModule 𝕜 C(I,B)) (t : I)

abbrev fiberTargetStar : Star (fiberModule H t).adjointable := inferInstance

def fiberAdjointableRepresentation {A : Type*}
    [NonUnitalNonAssocSemiring A] [Module 𝕜 A] (r : A →ₙₐ[𝕜] H.adjointable) :
    A →ₙₐ[𝕜] ((fiberModule H t).V →L[𝕜] (fiberModule H t).V) :=
  (fiberModule H t).adjointable.val.toNonUnitalAlgHom.comp ((fiberOperatorHom H t).toNonUnitalAlgHom.comp r)

def fiberTranslateOperator {G : Type*} [Group G] {β : IsometricAction 𝕜 G B}
    (E : EquivariantHilbertModule (sectionAction (J:=I) β)) (s : I) (g : G) :
    ((fiberModule E.hilbert s).V →L[𝕜] (fiberModule E.hilbert s).V) →L[𝕜]
      ((fiberModule E.hilbert s).V →L[𝕜] (fiberModule E.hilbert s).V) :=
  (fiberEquivariant E s).translateMap g

private def fiberEquivarianceDefect {G : Type*} [Group G] {β : IsometricAction 𝕜 G B}
    (E : EquivariantHilbertModule (sectionAction (J:=I) β)) (s : I) (g : G)
    (T b : E.hilbert.adjointable) : (fiberModule E.hilbert s).V →L[𝕜] (fiberModule E.hilbert s).V :=
  (fiberTranslateOperator E s g (fiberOperator E.hilbert s T).val - (fiberOperator E.hilbert s T).val) *
    (fiberOperator E.hilbert s b).val

private theorem fiberEquivarianceDefect_eq {G : Type*} [Group G] {β : IsometricAction 𝕜 G B}
    (E : EquivariantHilbertModule (sectionAction (J:=I) β)) (s : I) (g : G) (T b : E.hilbert.adjointable) :
    fiberEquivarianceDefect E s g T b = (fiberOperator E.hilbert s ((E.translate g T-T)*b)).val := by
  let f := fiberOperatorHom E.hilbert s
  have hf : ((fiberEquivariant E s).translate g (f T)-f T)*f b = f ((E.translate g T-T)*b) :=
    (congrArg (fun u : (fiberModule E.hilbert s).adjointable => (u-f T)*f b) (fiber_translate E s g T)).trans
      ((congrArg (fun u : (fiberModule E.hilbert s).adjointable => u*f b)
        (map_sub f (E.translate g T) T).symm).trans (map_mul f _ b).symm)
  exact congrArg Subtype.val hf

private theorem continuous_fiberOperator : Continuous (fiberOperatorHom H t) :=
  AddMonoidHomClass.continuous_of_bound (fiberOperatorHom H t) 1
    (fun S => (norm_fiberOperator_le H t S).trans_eq (one_mul _).symm)

end

open Bost.KK.External.CoefficientQuotient
  (denseGradeIsometry denseGradeIsometry_eval denseGradeIsometry_square denseGradeIsometry_natural denseGradeIsometry_pair)

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [Fact (IsCStar ℂ B)]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  {κA : CoefficientGrading α} {κB : CoefficientGrading β}
  (P : GradedKasparovCycle κA (κB.sectionGrading (J:=I))) (t : I)

local notation "M" => P.E.hilbert
local notation "N" => fiberModule (𝕜:=ℂ) (B:=B) (M) t
local notation "F" => fiberOperatorHom (M) t
local notation "ev" => evaluation (M) t
local notation "Ef" => fiberEquivariant P.E t

theorem fiberGrade_norm (x : (M).V) : ‖ev (P.grading x)‖=‖ev x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (N).inner_norm,← (N).inner_norm,evaluation_inner,evaluation_inner,
    P.grading_inner,CoefficientGrading.section_apply,κB.norm_grade]

def fiberGrade : (N).V →ₗᵢ[ℂ] (N).V :=
  denseGradeIsometry (ev) P.grading (dense_evaluation (M) t) (fiberGrade_norm P t)

theorem fiberGrade_eval (x : (M).V) : fiberGrade P t (ev x)=ev (P.grading x) :=
  denseGradeIsometry_eval (ev) P.grading (dense_evaluation (M) t) (fiberGrade_norm P t) x

theorem fiberGrade_right (x : (N).V) (b : B) :
    fiberGrade P t ((N).right b x)=(N).right (κB.grade b) (fiberGrade P t x) := by
  let f : C(I,B) := ContinuousMap.const I b
  let f' := (κB.sectionGrading (J:=I)).grade f
  have h₁ (y : (M).V) : (N).right b (ev y)=ev ((M).right f y) :=
    (evaluation_right (M) t y f).symm
  have h₂ (y : (M).V) : (N).right (κB.grade b) (ev y)=ev ((M).right f' y) :=
    (evaluation_right (M) t y f').symm
  exact denseGradeIsometry_natural (ev) P.grading (dense_evaluation (M) t) (fiberGrade_norm P t)
    ((N).right b) ((N).right (κB.grade b)) ((N).right b).continuous ((N).right (κB.grade b)).continuous
    ((M).right f) ((M).right f') h₁ h₂ (fun y => P.grading_right y f) x

theorem fiberGrade_inner (x y : (N).V) :
    (N).inner (fiberGrade P t x) (fiberGrade P t y)=κB.grade ((N).inner x y) := by
  exact denseGradeIsometry_pair (ev) P.grading (dense_evaluation (M) t) (fiberGrade_norm P t)
    (M).inner (N).inner (fun b : C(I,B) => b t)
    (κB.sectionGrading (J:=I)).grade κB.grade (N).continuous_pairing
    (AddMonoidHomClass.isometry_of_norm κB.grade κB.norm_grade).continuous
    (evaluation_inner (M) t) (fun _ => rfl) P.grading_inner x y

def fiberGrading : GradedModuleData κB (Ef) where
  grading := fiberGrade P t
  grading_square :=
    denseGradeIsometry_square (ev) P.grading (dense_evaluation (M) t) (fiberGrade_norm P t) P.grading_square
  grading_right := fiberGrade_right P t
  grading_inner := fiberGrade_inner P t
  grading_equivariant g x :=
    denseGradeIsometry_natural (ev) P.grading (dense_evaluation (M) t) (fiberGrade_norm P t)
      ((Ef).act g) ((Ef).act g) ((Ef).act g).continuous ((Ef).act g).continuous
      (P.E.act g) (P.E.act g) (fiberAct_eval P.E t g) (fiberAct_eval P.E t g)
      (P.grading_equivariant g) x

local instance fiberSourceRing : Ring (M).adjointable := (M).adjointableRing
local instance fiberTargetRing : Ring (N).adjointable := (N).adjointableRing
local instance fiberSourceStarRing : StarRing (M).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (M)
local instance gradedFiberTargetStar : Star (N).adjointable := fiberTargetStar (M) t
local instance fiberTargetVectorNorm : NormedAddCommGroup (N).V := (N).normedGroup
local instance fiberTargetVectorSpace : NormedSpace ℂ (N).V := (N).normedSpace

local notation "R" => P.correspondence.correspondenceAdjRep
local notation "fiberTranslation" => fiberTranslateOperator (𝕜:=ℂ) (B:=B) P.E t

def gradedFiberRepresentation : A →ₙₐ[ℂ] ((N).V →L[ℂ] (N).V) :=
  fiberAdjointableRepresentation (𝕜:=ℂ) (B:=B) (M) t (R)

theorem gradedFiberRepresentation_apply (a : A) (x : (M).V) :
    gradedFiberRepresentation P t a (ev x)=ev (P.representation a x) :=
  fiberOperator_apply (M) t ((R) a) x

theorem gradedFiberRepresentation_bound (a : A) : ‖gradedFiberRepresentation P t a‖ ≤ ‖a‖ :=
  calc
    ‖gradedFiberRepresentation P t a‖ ≤ ‖P.representation a‖ :=
      norm_fiberOperator_le (M) t ((R) a)
    _ ≤ ‖a‖ := P.representation_bound a

theorem gradedFiberTranslate (g : G) (S : (M).adjointable) :
    (fiberTranslation) g ((F) S).val=((F) (P.E.translate g S)).val :=
  congrArg (fun U : (N).adjointable => U.val) (fiber_translate P.E t g S)

private theorem gradedFiberEquivariance (g : G) (a : A) :
    fiberEquivarianceDefect P.E t g P.operator ((R) a) =
      ((F) ((P.E.translate g P.operator-P.operator)*(R) a)).val :=
  fiberEquivarianceDefect_eq P.E t g P.operator ((R) a)

theorem gradedFiberRepresentation_star (a : A) :
    (N).IsAdjoint (gradedFiberRepresentation P t a) (gradedFiberRepresentation P t (star a)) := by
  change (N).IsAdjoint ((F) ((R) a)).val ((F) ((R) (star a))).val
  have h : (F) ((R) (star a)) = star ((F) ((R) a)) :=
    (congrArg (F) (P.correspondence.repAdj_star a).symm).trans (map_star (F) ((R) a))
  exact Eq.mp (congrArg (fun S : (N).adjointable => (N).IsAdjoint ((F) ((R) a)).val S.val) h.symm)
    ((N).isAdjoint_star ((F) ((R) a)))

theorem gradedFiberRepresentation_equivariant (g : G) (a : A) :
    (fiberTranslation) g (gradedFiberRepresentation P t a) = gradedFiberRepresentation P t (α g a) := by
  have h : P.E.translate g ((R) a) = (R) (α g a) := Subtype.ext (P.representation_equivariant g a)
  exact (gradedFiberTranslate P t g ((R) a)).trans
    (congrArg (fun S : (M).adjointable => ((F) S).val) h)

theorem gradedFiberRepresentation_grade (a : A) (x : (N).V) :
    fiberGrade P t (gradedFiberRepresentation P t a x)=gradedFiberRepresentation P t (κA.grade a) (fiberGrade P t x) :=
  denseGradeIsometry_natural (ev) P.grading (dense_evaluation (M) t) (fiberGrade_norm P t)
    (gradedFiberRepresentation P t a) (gradedFiberRepresentation P t (κA.grade a))
    (gradedFiberRepresentation P t a).continuous (gradedFiberRepresentation P t (κA.grade a)).continuous
    (P.representation a) (P.representation (κA.grade a))
    (gradedFiberRepresentation_apply P t a) (gradedFiberRepresentation_apply P t (κA.grade a))
    (P.representation_grade a) x

theorem gradedFiberCompact_commutator (a : A) :
    (((F) P.operator*(F) ((R) a)-(F) ((R) (κA.grade a))*(F) P.operator).val) ∈ (N).compactOperators := by
  let f := F
  let T := P.operator
  let b := (R) a
  let b' := (R) (κA.grade a)
  let S : (M).adjointable := T*b-b'*T
  have he : f S=f T*f b-f b'*f T :=
    (map_sub f (T*b) (b'*T)).trans (congrArg₂ Sub.sub (map_mul f T b) (map_mul f b' T))
  exact congrArg (fun U : (N).adjointable => U.val) he ▸
    fiberOperator_compact (M) t (T := S) (P.compact_commutator a)

theorem gradedFiberCompact_square (a : A) :
    ((((F) P.operator*(F) P.operator-1)*(F) ((R) a)).val) ∈ (N).compactOperators := by
  let f := F
  let T := P.operator
  let b := (R) a
  let S : (M).adjointable := T*T-1
  have hS : f S=f T*f T-1 :=
    (map_sub f (T*T) 1).trans (congrArg₂ Sub.sub (map_mul f T T) (map_one f))
  have he := (map_mul f S b).trans (congrArg (fun U : (N).adjointable => U*f b) hS)
  exact congrArg (fun U : (N).adjointable => U.val) he ▸
    fiberOperator_compact (M) t (T := S*b) (P.compact_square a)

theorem gradedFiberCompact_adjoint (a : A) :
    ((((F) P.operator-star ((F) P.operator))*(F) ((R) a)).val) ∈ (N).compactOperators := by
  let f := F
  let T := P.operator
  let b := (R) a
  let S : (M).adjointable := T-star T
  have hS : f S=f T-star (f T) :=
    (map_sub f T (star T)).trans (congrArg (f T-·) (map_star f T))
  have he := (map_mul f S b).trans (congrArg (fun U : (N).adjointable => U*f b) hS)
  have hk : (f (S*b)).val ∈ (N).compactOperators :=
    fiberOperator_compact (M) t (T := S*b) (P.compact_adjoint a)
  exact Eq.mp (congrArg (fun U : (N).adjointable => U.val ∈ (N).compactOperators) he) hk

def gradedFiberCycle : GradedKasparovCycle κA κB where
  E := Ef
  countablyGenerated := countablyGenerated_fiber (M) t P.countablyGenerated
  grading := fiberGrade P t
  grading_square := (fiberGrading P t).grading_square
  grading_right := (fiberGrading P t).grading_right
  grading_inner := (fiberGrading P t).grading_inner
  grading_equivariant := (fiberGrading P t).grading_equivariant
  representation := gradedFiberRepresentation P t
  representation_star := gradedFiberRepresentation_star P t
  representation_bound := gradedFiberRepresentation_bound P t
  representation_grade a x := by
    change fiberGrade P t (gradedFiberRepresentation P t a x) =
      gradedFiberRepresentation P t (κA.grade a) (fiberGrade P t x)
    exact gradedFiberRepresentation_grade P t a x
  representation_equivariant := gradedFiberRepresentation_equivariant P t
  operator := fiberOperator (M) t P.operator
  operator_odd x := by
    change fiberGrade P t (((F) P.operator).val x)=-((F) P.operator).val (fiberGrade P t x)
    refine (dense_evaluation (M) t).induction_on x (isClosed_eq
      ((fiberGrade P t).continuous.comp ((F) P.operator).val.continuous)
      ((((F) P.operator).val.continuous.comp (fiberGrade P t).continuous).neg)) fun y => ?_
    change fiberGrade P t ((fiberOperator (M) t P.operator).val (ev y)) =
      -(fiberOperator (M) t P.operator).val (fiberGrade P t (ev y))
    rw [fiberOperator_apply,fiberGrade_eval,fiberGrade_eval,fiberOperator_apply,P.operator_odd,map_neg]
  compact_commutator := gradedFiberCompact_commutator P t
  compact_square := gradedFiberCompact_square P t
  compact_adjoint := gradedFiberCompact_adjoint P t
  compact_equivariance g a := by
    change fiberEquivarianceDefect P.E t g P.operator ((R) a) ∈ (N).compactOperators
    exact (gradedFiberEquivariance P t g a).symm ▸
      fiberOperator_compact (M) t (T := (P.E.translate g P.operator-P.operator)*(R) a) (P.compact_equivariance g a)
  continuous_domain := P.continuous_domain
  continuous_codomain := ⟨fun b =>
    (ContinuousMap.evalCLM ℂ t).continuous.comp
      (P.continuous_codomain.continuous_orbit (ContinuousMap.const I b))⟩
  continuous_module := by
    refine ⟨fun v => ?_⟩
    refine Bost.KK.External.continuous_of_dense_isometric (fun g : G => (fiberAct P.E t g : (N).V → _))
      (fun g => (fiberAct P.E t g).isometry) (dense_evaluation (M) t) ?_ v
    rintro _ ⟨x,rfl⟩
    simp only [fiberAct_eval]
    exact (ev).continuous.comp (P.continuous_module.continuous_orbit x)
  continuous_equivariance_defect a := by
    let T (g : G) : (M).adjointable := (P.E.translate g P.operator-P.operator)*(R) a
    have hT : Continuous T := (P.continuous_equivariance_defect a).subtype_mk _
    change Continuous fun g : G => fiberEquivarianceDefect P.E t g P.operator ((R) a)
    have he : (fun g : G => fiberEquivarianceDefect P.E t g P.operator ((R) a)) =
        fun g : G => fiberOperatorCLM (M) t (T g) := funext fun g => gradedFiberEquivariance P t g a
    rw [he]
    exact (fiberOperatorCLM (M) t).continuous.comp hT

def gradedFiberEvaluation : GradedFiberEvaluation P t (gradedFiberCycle P t) where
  map := ev
  dense := dense_evaluation (M) t
  right := evaluation_right (M) t
  inner := evaluation_inner (M) t
  action g x := (fiberAct_eval P.E t g x).symm
  grading x := (fiberGrade_eval P t x).symm
  representation a x := (gradedFiberRepresentation_apply P t a x).symm
  operator x := (fiberOperator_apply (M) t P.operator x).symm

theorem gradedFiberCycle_selfAdjoint (h : star P.operator=P.operator) :
    @star _ (fiberTargetStar (M) t) (P.gradedFiberCycle t).operator=(P.gradedFiberCycle t).operator :=
  (map_star (F) P.operator).symm.trans (congrArg (F) h)

theorem gradedFiberCycle_orbit (h : Continuous fun g : G => P.E.translate g P.operator) :
    Continuous fun g : G => (P.gradedFiberCycle t).E.translate g (P.gradedFiberCycle t).operator := by
  exact ((continuous_fiberOperator (M) t).comp h).congr fun g => (fiber_translate P.E t g P.operator).symm

end Bost.Analytic.GradedKasparovCycle
