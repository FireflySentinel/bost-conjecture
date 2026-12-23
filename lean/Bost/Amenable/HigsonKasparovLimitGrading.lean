module

public import Bost.Amenable.HigsonKasparovStageGrading
public import Bost.Amenable.HigsonKasparovAffineLimit
public import Bost.Amenable.HigsonKasparovBottPointShift
public import Bost.Amenable.HigsonKasparovBottNormalizedStage
public import Bost.Analytic.GradedKasparovCycle

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {m n : ℕ}

theorem stageGrading_affineIso (e : RealVec m ≃ᵃⁱ[ℝ] RealVec n) (f : Stage m) :
    stageGrading n (stageOfAffineIso e f) = stageOfAffineIso e (stageGrading m f) := by
  have he := dim_eq_of_affineIso e
  subst n
  rw [stageOfAffineIso_same,stageOfAffineIso_same,stageGrading_affine]

theorem stageGrading_bottFunction_zeroDim (hm : m=0) (f : C₀(ℝ,ℂ)) (hOdd : ∀ r, f (-r) = -f r) :
    stageGrading m (bottFunction f) = -bottFunction f := by
  subst m
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [stageGrading_apply,bottFunction_dim_zero]
  change stageFiberAction (gradeNeg 0) (algebraMap ℂ (SpinOps 0) (f (-x.1))) = -(bottFunction f x)
  rw [bottFunction_dim_zero]
  calc
    _ = algebraMap ℂ (SpinOps 0) (f (-x.1)) := (stageFiberAction (gradeNeg 0)).toStarAlgHom.commutes _
    _ = _ := by rw [hOdd,map_neg]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem finiteAffineTransition_grade {P Q : FiniteAffineStage H} (h : P ≤ Q) (f : finiteAffineAlg P) :
    stageGrading (finiteAffineDim H Q) (finiteAffineTransition h f) =
      finiteAffineTransition h (stageGrading (finiteAffineDim H P) f) := by
  let e := (finiteAffineAdaptedChart H P Q h).trans (finiteAffineChart H Q).symm
  change stageGrading _ (stageOfAffineIso e (stageTransition _ _ f)) =
    stageOfAffineIso e (stageTransition _ _ (stageGrading _ f))
  rw [stageGrading_affineIso,stageGrading_transition]

variable (H)

def gradingStageMap (P : FiniteAffineStage H) : finiteAffineAlg P →⋆ₙₐ[ℂ] HilbertAlgebra H :=
  (hilbertStageInclude H P).comp (stageGrading (finiteAffineDim H P))

theorem gradingStageMap_compatible (P Q : FiniteAffineStage H) (h : P ≤ Q) (f : finiteAffineAlg P) :
    gradingStageMap H Q (affineSystem H P Q h f) = gradingStageMap H P f := by
  change hilbertStageInclude H Q (stageGrading _ (finiteAffineTransition h f)) =
    hilbertStageInclude H P (stageGrading _ f)
  rw [finiteAffineTransition_grade,hilbertStageInclude_map]

def hilbertAlgebraGrade : HilbertAlgebra H →⋆ₙₐ[ℂ] HilbertAlgebra H :=
  @IsometricLimit.completeStageLift (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (finiteAffineAlg (H:=H)) (affineStageCStar H) (affineSystem H) (affineDirectedSystem H) (affineSystemFact H)
    (HilbertAlgebra H) (hilbertAlgebraCStar H) (gradingStageMap H) (gradingStageMap_compatible H)

theorem hilbertAlgebraGrade_stage (P : FiniteAffineStage H) (f : finiteAffineAlg P) :
    hilbertAlgebraGrade H (hilbertStageInclude H P f) = hilbertStageInclude H P (stageGrading _ f) :=
  @IsometricLimit.completeStageLift_include (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (finiteAffineAlg (H:=H)) (affineStageCStar H) (affineSystem H) (affineDirectedSystem H) (affineSystemFact H)
    (HilbertAlgebra H) (hilbertAlgebraCStar H) (gradingStageMap H) (gradingStageMap_compatible H) P f

theorem continuous_hilbertAlgebraGrade : Continuous (hilbertAlgebraGrade H) :=
  AlgebraCompletion.continuous_of_contracting _ (NonUnitalStarAlgHom.norm_apply_le (hilbertAlgebraGrade H))

theorem hilbertAlgebraGrade_involutive : Function.Involutive (hilbertAlgebraGrade H) := by
  intro x
  let q := hilbertAlgebraGrade H
  have hc : IsClosed {a : HilbertAlgebra H | q (q a)=a} :=
    isClosed_eq ((continuous_hilbertAlgebraGrade H).comp (continuous_hilbertAlgebraGrade H)) continuous_id
  apply hc.closure_subset_iff.mpr _ (dense_hilbertStageIncludes H x)
  intro a ha
  obtain ⟨P,f,rfl⟩ := mem_iUnion.mp ha
  change hilbertAlgebraGrade H (hilbertAlgebraGrade H (hilbertStageInclude H P f)) = _
  rw [hilbertAlgebraGrade_stage,hilbertAlgebraGrade_stage,stageGrading_involutive]

theorem globalBottApproximant_odd (n : ℕ) :
    hilbertAlgebraGrade H (globalBottApproximant H n) = -globalBottApproximant H n := by
  rw [globalBottApproximant,hilbertAlgebraGrade_stage]
  have h : finiteAffineDim H (affineOriginStage H) = 0 := pointStage_dim 0
  rw [stageGrading_bottFunction_zeroDim h _ (bottApproximant_neg n)]
  exact map_neg (hilbertStageInclude H (affineOriginStage H)) _

theorem globalBottTransform_odd (x : HilbertAlgebra H) :
    hilbertAlgebraGrade H ((globalBottTransform H).fst x) =
      -(globalBottTransform H).fst (hilbertAlgebraGrade H x) := by
  let f := globalBottApproximant H
  let F := globalBottTransform H
  let q := hilbertAlgebraGrade H
  have ht (a : HilbertAlgebra H) : Tendsto (fun n => f n*a) atTop (𝓝 (F.fst a)) :=
    StrictLimit.tendsto_left f 1 zero_le_one (norm_globalBottApproximant H) _ _ a
  have hl := ((continuous_hilbertAlgebraGrade H).tendsto (F.fst x)).comp (ht x)
  have hr := (ht (q x)).neg
  change Tendsto (fun n => q (f n*x)) atTop _ at hl
  have he (n : ℕ) : q (f n*x) = -(f n*q x) := by
    rw [map_mul,globalBottApproximant_odd,neg_mul]
  simp_rw [he] at hl
  exact tendsto_nhds_unique hl hr

variable {H} {G : Type*} [Group G] [TopologicalSpace G] (A : AffineData H G)

omit [TopologicalSpace G] in
theorem finiteAffineMove_grade (g : G) (P : FiniteAffineStage H) (f : finiteAffineAlg P) :
    stageGrading _ (finiteAffineMoveAlgEquiv A g P f) =
      finiteAffineMoveAlgEquiv A g P (stageGrading _ f) :=
  stageGrading_affineIso _ _

omit [TopologicalSpace G] in
theorem hilbertAlgebraGrade_equivariant_stage (g : G) (P : FiniteAffineStage H) (f : finiteAffineAlg P) :
    hilbertAlgebraGrade H (hilbertAlgebraAction A g (hilbertStageInclude H P f)) =
      hilbertAlgebraAction A g (hilbertAlgebraGrade H (hilbertStageInclude H P f)) := by
  rw [hilbertAlgebraAction_stage,hilbertAlgebraGrade_stage,hilbertAlgebraGrade_stage,hilbertAlgebraAction_stage]
  exact congrArg (hilbertStageInclude H (finiteAffineMove A g P)) (finiteAffineMove_grade A g P f)

omit [TopologicalSpace G] in
theorem hilbertAlgebraGrade_equivariant (g : G) (x : HilbertAlgebra H) :
    hilbertAlgebraGrade H (hilbertAlgebraAction A g x) = hilbertAlgebraAction A g (hilbertAlgebraGrade H x) := by
  let q := hilbertAlgebraGrade H
  let α := hilbertAlgebraAction A
  have hc : IsClosed {a : HilbertAlgebra H | q (α g a)=α g (q a)} :=
    isClosed_eq ((continuous_hilbertAlgebraGrade H).comp (α.continuous g)) ((α.continuous g).comp (continuous_hilbertAlgebraGrade H))
  apply hc.closure_subset_iff.mpr _ (dense_hilbertStageIncludes H x)
  intro a ha
  obtain ⟨P,f,rfl⟩ := mem_iUnion.mp ha
  exact hilbertAlgebraGrade_equivariant_stage A g P f

def hilbertAlgebraGrading : Bost.Analytic.CoefficientGrading (hilbertAlgebraAction A) where
  grade := hilbertAlgebraGrade H
  involutive := hilbertAlgebraGrade_involutive H
  equivariant := hilbertAlgebraGrade_equivariant A

end Bost.Amenable.HigsonKasparov
