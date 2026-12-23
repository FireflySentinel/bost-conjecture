module

public import Bost.Amenable.HigsonKasparovStageFiber
public import Bost.Amenable.HigsonKasparovStageZeroNorm
public import Bost.Amenable.HigsonKasparovAffineLimit

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap Metric
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H) (P : FiniteAffineStage H)

def stageZero : StageDeformation P →⋆ₙₐ[ℂ] finiteAffineAlg P :=
  deformationStageZero (finiteAffineDim H P)

def zeroSectionHom : StageDeformation P →⋆ₙₐ[ℂ] HilbertAlgebra H :=
  (hilbertStageInclude H P).comp (stageZero P)

def basicSection : stageCore P →⋆ₙₐ[ℂ]
    Sections (HilbertAlgebra H) (C₀(ℝ,Fock H →L[ℂ] Fock H)) :=
  pairSection (zeroSectionHom P) (fiberHom h P) (continuous_fiberHom h P) (stageCore P)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem norm_stageZero (x : StageDeformation P) :
    ‖stageZero P x‖=‖suspendedMatrixEvaluateZero (I:=StageMatrixIndex (finiteAffineDim H P))
      (E:=RealVec (finiteAffineDim H P)) x‖ :=
  norm_deformationStageZero P x

omit [TopologicalSpace.SeparableSpace H] in
theorem basicSection_zero (x : stageCore P) :
    (basicSection h P x).1=hilbertStageInclude H P (stageZero P x.val) :=
  pairSection_fst _ _ _ _ x

omit [TopologicalSpace.SeparableSpace H] in
theorem basicSection_positive (x : stageCore P) (a : Time) :
    (basicSection h P x).2 a=fiberHom h P a x.val :=
  pairSection_snd _ _ _ _ x a

omit [TopologicalSpace.SeparableSpace H] in
theorem basicSection_end_zero (x : stageCore P) : (basicSection h P x).2 endTime=0 := by
  refine pairSection_snd_of _ _ (continuous_fiberHom h P) _ (fun u => u=0) x endTime ?_
  change stageEmbedding h P (positiveTime endTime) (stagePositive P endTime x.val)=0
  rw [stagePositive_endTime P x.val x.property,map_zero]

omit [TopologicalSpace.SeparableSpace H] in
theorem basicSection_compact (x : stageCore P) (a : Time) (s : ℝ) :
    IsCompactOperator ((basicSection h P x).2 a s) :=
  pairSection_snd_of _ _ (continuous_fiberHom h P) _ (fun u => ∀ s,IsCompactOperator (u s)) x a
    (compact_fiberHom h P x.val a) s

end Bost.Amenable.HigsonKasparov
