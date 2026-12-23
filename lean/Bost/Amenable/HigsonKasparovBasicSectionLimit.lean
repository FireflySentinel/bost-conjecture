module

public import Bost.Amenable.HigsonKasparovBasicSection

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap Metric
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H) (P : FiniteAffineStage H)

omit [TopologicalSpace.SeparableSpace H] in
theorem norm_limit_stage (x : StageDeformation P) :
    Tendsto (fun a => ‖fiberHom h P a x‖) zeroFilter (𝓝 ‖zeroSectionHom P x‖) :=
  tendsto_norm_of_norm_eq (fun a => fiberHom h P a x)
    (fun a => suspendedMatrixEvaluateAt (I:=StageMatrixIndex (finiteAffineDim H P))
      (E:=RealVec (finiteAffineDim H P)) a x) _ _
    (fun a => (norm_fiberHom h P x a).trans (norm_stagePositive P x a))
    ((norm_hilbertStageInclude H P (stageZero P x)).trans (norm_stageZero P x))
    (norm_suspendedMatrixEvaluate_tendsto x)

omit [TopologicalSpace.SeparableSpace H] in
theorem basicSection_norm_limit (x : stageCore P) :
    Tendsto (fun a => ‖(basicSection h P x).2 a‖) zeroFilter (𝓝 ‖(basicSection h P x).1‖) :=
  tendsto_norm_pairSection (zeroSectionHom P) (fiberHom h P) (continuous_fiberHom h P)
    (stageCore P) x (norm_limit_stage h P x.val)

end Bost.Amenable.HigsonKasparov
