module

public import Bost.Amenable.HigsonKasparovBasicFamily
public import Bost.Amenable.HigsonKasparovFieldDirac
public import Bost.Amenable.HigsonKasparovStageCutoff
public import Bost.Amenable.HigsonKasparovStageOriginElement

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Deformation ContinuousField FockSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (h : CompactWeight H)

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

def originDomainStage : DomainStage h :=
  ⟨affineOriginStage H, fun x hx => by
    have e : x = 0 := (AffineSubspace.mem_affineSpan_singleton ℝ H).mp hx
    rw [e]
    exact h.domain.zero_mem⟩

omit [CompleteSpace H] [SeparableSpace H] in
def cutCore (P : FiniteAffineStage H) (y : StageDeformation P) : stageCore P :=
  ⟨cutSuspended y, by
    change suspendedMatrixEvaluateAt (I := StageMatrixIndex (finiteAffineDim H P))
      (E := RealVec (finiteAffineDim H P)) ContinuousField.endTime (cutSuspended y) = 0
    exact suspendedMatrixEvaluateAt_cutSuspended y⟩

def originCoreElement (g : C₀(ℝ, ℂ)) : stageCore (affineOriginStage H) :=
  cutCore (affineOriginStage H) (originElement g)

theorem suspendedMatrixOperator_cutSuspended {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (a : Time) (y : C₀(ℝ, CStarMatrix I I (DeformationAlgebra E))) :
    suspendedMatrixOperator (Y := ℝ) (I := I) (evaluationTime (E := E) a) (cutSuspended y) =
      timeCut a • suspendedMatrixOperator (Y := ℝ) (I := I) (evaluationTime (E := E) a) y := by
  refine ZeroAtInftyContinuousMap.ext fun t => ?_
  have e : CStarMatrix.mapₙₐ (n := I) (evaluationTime (E := E) a) (cutMatrix I (y t)) =
      timeCut a • CStarMatrix.mapₙₐ (n := I) (evaluationTime (E := E) a) (y t) :=
    CStarMatrix.ext fun _ _ => rfl
  change matrixOperatorEquiv (I := I) (V := Deformation.L2 E)
      (CStarMatrix.mapₙₐ (n := I) (evaluationTime (E := E) a) (cutMatrix I (y t))) =
    timeCut a • matrixOperatorEquiv (I := I) (V := Deformation.L2 E)
      (CStarMatrix.mapₙₐ (n := I) (evaluationTime (E := E) a) (y t))
  rw [e, map_smul]

omit [CompleteSpace H] [SeparableSpace H] in
theorem stagePositive_cutSuspended (P : FiniteAffineStage H) (a : Time) (y : StageDeformation P) :
    stagePositive P a (cutSuspended y) = timeCut a • stagePositive P a y :=
  suspendedMatrixOperator_cutSuspended a y

section Family

variable {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I] {F : I → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (σ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((σ i x).2 t s)) (hσ : IsBasicFamily σ)

def familyLift (i : I) (x : F i) : DiracExtension σ hc hσ :=
  ⟨diracSections σ hc i x,
    basic_mem_field (diracSections σ hc) (isBasicFamily_diracSections σ hc hσ) i x⟩

omit [CompleteSpace H] [SeparableSpace H] in
theorem diracQuotient_familyLift (i : I) (x : F i) :
    diracQuotient σ hc hσ (familyLift σ hc hσ i x) = (σ i x).1 := rfl

omit [CompleteSpace H] [SeparableSpace H] in
theorem familyLift_value (i : I) (x : F i) (t : Time) (s : ℝ) :
    (((familyLift σ hc hσ i x).val.2 t) s).val = (σ i x).2 t s :=
  congrArg (fun f : OperatorFiber H => f s)
    (map_restrictPath (fiberInclusion H) isometry_fiberInclusion (σ i)
      (fun y u => mem_range_fiberInclusion _ (hc i y u)) x t)

end Family

def stageSectionLift (hcompat : BasicCompatible h) (i : DomainStage h) (x : stageCore i.val) :
    DiracExtension (basicFamily h) (basicFamily_compact h) (isBasicFamily_basicFamily h hcompat) :=
  familyLift (basicFamily h) (basicFamily_compact h) (isBasicFamily_basicFamily h hcompat) i x

theorem diracQuotient_stageSectionLift (hcompat : BasicCompatible h) (i : DomainStage h)
    (x : stageCore i.val) :
    diracQuotient (basicFamily h) (basicFamily_compact h) (isBasicFamily_basicFamily h hcompat)
        (stageSectionLift h hcompat i x) =
      hilbertStageInclude H i.val (stageZero i.val x.val) :=
  (diracQuotient_familyLift (basicFamily h) (basicFamily_compact h)
    (isBasicFamily_basicFamily h hcompat) i x).trans (basicSection_zero h i.val x)

def originSectionLift (hcompat : BasicCompatible h) (g : C₀(ℝ, ℂ)) :
    DiracExtension (basicFamily h) (basicFamily_compact h) (isBasicFamily_basicFamily h hcompat) :=
  stageSectionLift h hcompat (originDomainStage h) (originCoreElement g)

theorem diracQuotient_originSectionLift_unit (hcompat : BasicCompatible h) (g : C₀(ℝ, ℂ)) :
    diracQuotient (basicFamily h) (basicFamily_compact h) (isBasicFamily_basicFamily h hcompat)
        (originSectionLift h hcompat g) =
      dualDiracMorphism H ⟨1, le_refl (1 : ℝ)⟩ g := by
  refine (diracQuotient_stageSectionLift h hcompat (originDomainStage h)
    (originCoreElement g)).trans ?_
  change hilbertStageInclude H (affineOriginStage H)
    (stageZero (affineOriginStage H) (cutSuspended (originElement g))) = _
  rw [stageZero_cutSuspended]
  exact zeroSectionHom_originElement g

end Bost.Amenable.HigsonKasparov
