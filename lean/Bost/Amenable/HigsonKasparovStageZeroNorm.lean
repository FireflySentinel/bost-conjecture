module

public import Bost.Amenable.HigsonKasparovStagePositiveNorm
public import Bost.Amenable.HigsonKasparovDeformationStage
public import Bost.Amenable.HigsonKasparovContinuousField
public import Bost.Amenable.HigsonKasparovConjugation

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap Metric
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedSymbolOrder suspendedSymbolStarOrder complexOrder complexStarOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H) (P : FiniteAffineStage H)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem norm_deformationStageZero (x : StageDeformation P) :
    ‖deformationStageZero (finiteAffineDim H P) x‖=
      ‖suspendedMatrixEvaluateZero (I:=StageMatrixIndex (finiteAffineDim H P))
        (E:=RealVec (finiteAffineDim H P)) x‖ :=
  norm_suspendedMatrixPoint (evaluationZero (E:=RealVec (finiteAffineDim H P)))
    (spinOperatorEquiv (finiteAffineDim H P)).toNonUnitalStarAlgHom
    (spinOperatorEquiv (finiteAffineDim H P)).injective
    (deformationStageCoordinates (finiteAffineDim H P)) x

end Bost.Amenable.HigsonKasparov
