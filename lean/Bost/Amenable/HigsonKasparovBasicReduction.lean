module

public import Bost.Amenable.HigsonKasparovStageKernel
public import Bost.Amenable.HigsonKasparovBasicDense

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation ContinuousField Bost.Analytic

attribute [local irreducible] finiteAffineDim

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

theorem exists_basic_of_elementary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (h : CompactWeight H)
    (P Q : FiniteAffineStage H)
    (hg : ∀ (g : C₀(ℝ,ℂ)) (M : endKernel (finiteAffineDim H P)),
      ∃ y : stageCore Q,basicSection h Q y-
        basicSection h P (endInclusion P (scalarCoefficientSection g M)) ∈ nullSections _ _)
    (x : stageCore P) :
    ∃ y : stageCore Q,basicSection h Q y-basicSection h P x ∈ nullSections _ _ :=
  mem_of_kernelGenerators (matrixEvaluateAt (I:=StageMatrixIndex (finiteAffineDim H P))
    (E:=RealVec (finiteAffineDim H P)) endTime) (stageCore P) (mem_stageCore_of P)
    (eval_of_mem_stageCore P) (basicSection h P) _ (isClosed_basicRange h Q)
    (fun _ ha _ hb => add_mem_basicRange h Q ha hb) hg x

end Bost.Amenable.HigsonKasparov
