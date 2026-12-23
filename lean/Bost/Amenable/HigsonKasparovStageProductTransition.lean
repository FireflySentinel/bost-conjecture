module

public import Bost.Amenable.HigsonKasparovDeformationTensorReal
public import Bost.Amenable.HigsonKasparovBottSectionZero
public import Bost.Amenable.HigsonKasparovStageProductZero

@[expose] public noncomputable section

open Filter Topology Set ContinuousLinearMap
open scoped ZeroAtInfty TensorProduct

namespace Bost.Amenable.HigsonKasparov

open Deformation
open Schrodinger (leftPart rightPart)

variable {m k : ℕ}

theorem deformationStageZero_stageProduct_apply
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (N : SuspendedMatrixDeformation (StageMatrixIndex k) (RealVec k)) (x : StageSpace (m+k)) :
    deformationStageZero (m+k) (stageProduct M N) x=
      splitSpinHom m k (firstTensor (Bost.Amenable.Fock m) (Bost.Amenable.Fock k)
          (spinOperatorEquiv m (CStarMatrix.ofMatrix fun i j => evaluationZero (M i j)
            (leftPart m k x.2.2,(2*Real.pi)⁻¹ • leftPart m k x.2.1)))*
        secondTensor (Bost.Amenable.Fock m) (Bost.Amenable.Fock k)
          (spinOperatorEquiv k (CStarMatrix.ofMatrix fun i j => evaluationZero (N x.1 i j)
            (rightPart m k x.2.2,(2*Real.pi)⁻¹ • rightPart m k x.2.1)))) := by
  refine (deformationStageZero_apply (stageProduct M N) x).trans ?_
  refine (congrArg (spinOperatorEquiv (m+k)) (stageProduct_phase M N x)).trans ?_
  exact spinOperatorEquiv_product
    (CStarMatrix.ofMatrix fun i j => evaluationZero (M i j)
      (leftPart m k x.2.2,(2*Real.pi)⁻¹ • leftPart m k x.2.1))
    (CStarMatrix.ofMatrix fun i j => evaluationZero (N x.1 i j)
      (rightPart m k x.2.2,(2*Real.pi)⁻¹ • rightPart m k x.2.1))

theorem stageTransition_value (f : Stage m) (x : StageSpace (m+k)) (p : StageSpace k)
    (q : RealVec m × RealVec m) (hp : splitStageCoordinates m k x=(p,q)) :
    stageTransition m k f x=splitSpinHom m k (splitSpectralEval (p,q)
      (f (bottRadius p,q),f (-bottRadius p,q))) := by
  have h : stageTransition m k f x=splitSpinHom m k (transitionFunction (n:=k) f
      (splitStageCoordinates m k x)) := splitStageFunction_apply _ x
  rw [h,hp,transitionFunction_apply]
  rfl

theorem splitStageCoordinates_value (x : StageSpace (m+k)) :
    splitStageCoordinates m k x=((x.1,(rightPart m k x.2.1,rightPart m k x.2.2)),
      (leftPart m k x.2.1,leftPart m k x.2.2)) := rfl

end Bost.Amenable.HigsonKasparov
