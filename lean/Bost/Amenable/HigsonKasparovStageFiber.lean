module

public import Bost.Amenable.HigsonKasparovStageEmbeddingContinuity
public import Bost.Amenable.HigsonKasparovStagePositive
public import Bost.Amenable.HigsonKasparovStagePositiveNorm

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap Metric
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H) (P : FiniteAffineStage H)

def positiveTime (a : Time) : Ioi (0:ℝ) := ⟨a.val,a.property.1⟩

theorem continuous_positiveTime : Continuous positiveTime :=
  continuous_subtype_val.subtype_mk _

def stagePositive (a : Time) :
    StageDeformation P →⋆ₙₐ[ℂ] C₀(ℝ,SpinSpace P →L[ℂ] SpinSpace P) :=
  deformationStagePositive (finiteAffineDim H P) a

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem continuous_stagePositive_apply (x : StageDeformation P) :
    Continuous fun a : Time => stagePositive P a x :=
  continuous_stagePositive P x

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem compact_stagePositive (x : StageDeformation P) (a : Time) (t : ℝ) :
    IsCompactOperator (stagePositive P a x t) :=
  deformationStagePositive_compact (finiteAffineDim H P) a x t

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem norm_stagePositive (x : StageDeformation P) (a : Time) :
    ‖stagePositive P a x‖=‖suspendedMatrixEvaluateAt (I:=StageMatrixIndex (finiteAffineDim H P))
      (E:=RealVec (finiteAffineDim H P)) a x‖ :=
  norm_deformationStagePositive P a x

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem stagePositive_endTime (x : StageDeformation P) (hx : x ∈ stageCore P) :
    stagePositive P endTime x=0 := by
  refine ZeroAtInftyContinuousMap.ext fun t => ?_
  have h₁ : matrixEvaluateAt (I:=StageMatrixIndex (finiteAffineDim H P))
      (E:=RealVec (finiteAffineDim H P)) endTime (x t)=0 :=
    congrArg (fun f => f t) hx
  change (matrixOperatorEquiv (I:=StageMatrixIndex (finiteAffineDim H P))
    (V:=Deformation.L2 (RealVec (finiteAffineDim H P)))) (matrixEvaluateAt
      (I:=StageMatrixIndex (finiteAffineDim H P)) (E:=RealVec (finiteAffineDim H P)) endTime (x t))=0
  rw [h₁,map_zero]

def fiberHom (a : Time) : StageDeformation P →⋆ₙₐ[ℂ] C₀(ℝ,Fock H →L[ℂ] Fock H) :=
  (stageEmbedding h P (positiveTime a)).comp (stagePositive P a)

omit [TopologicalSpace.SeparableSpace H] in
theorem norm_fiberHom (x : StageDeformation P) (a : Time) :
    ‖fiberHom h P a x‖=‖stagePositive P a x‖ :=
  norm_stageEmbedding h P (positiveTime a) (stagePositive P a x)

omit [TopologicalSpace.SeparableSpace H] in
theorem continuous_fiberHom (x : StageDeformation P) : Continuous fun a => fiberHom h P a x :=
  continuous_family_apply (fun a => stageEmbedding h P (positiveTime a))
    (fun a => stagePositive P a x) (continuous_stagePositive_apply P x) fun b =>
    (continuous_stageEmbedding h P (stagePositive P b x)
      (compact_stagePositive P x b)).comp continuous_positiveTime

omit [TopologicalSpace.SeparableSpace H] in
theorem compact_fiberHom (x : StageDeformation P) (a : Time) (s : ℝ) :
    IsCompactOperator (fiberHom h P a x s) :=
  compact_stageEmbedding h P (positiveTime a) (stagePositive P a x) (compact_stagePositive P x a) s

end Bost.Amenable.HigsonKasparov
