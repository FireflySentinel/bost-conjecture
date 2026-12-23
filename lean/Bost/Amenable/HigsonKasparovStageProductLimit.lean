module

public import Bost.Amenable.HigsonKasparovDeformationTensorReal
public import Bost.Amenable.HigsonKasparovBottSectionZero
public import Bost.Amenable.HigsonKasparovStageProductTransition

@[expose] public noncomputable section

open Filter Topology Set ContinuousLinearMap
open scoped ZeroAtInfty TensorProduct

namespace Bost.Amenable.HigsonKasparov

open Deformation
open Schrodinger (leftPart rightPart)

variable {m k : ℕ}

theorem deformationStageZero_stageProduct (g : C₀(ℝ,ℂ))
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (z₀ : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m))
    (hz : ∀ t i j,z₀ t i j=g t • M i j)
    (N : SuspendedMatrixDeformation (StageMatrixIndex k) (RealVec k))
    (hN : deformationStageZero k N=bottFunction g) :
    deformationStageZero (m+k) (stageProduct M N)=
      stageTransition m k (deformationStageZero m z₀) := by
  refine ZeroAtInftyContinuousMap.ext fun x => ?_
  have h₁ : spinOperatorEquiv k (CStarMatrix.ofMatrix fun i j => evaluationZero (N x.1 i j)
        (rightPart m k x.2.2,(2*Real.pi)⁻¹ • rightPart m k x.2.1))=
      bottSpectralEval (x.1,(rightPart m k x.2.1,rightPart m k x.2.2))
        (g (bottRadius (x.1,(rightPart m k x.2.1,rightPart m k x.2.2))),
          g (-bottRadius (x.1,(rightPart m k x.2.1,rightPart m k x.2.2)))) := by
    have h := deformationStageZero_apply N (x.1,(rightPart m k x.2.1,rightPart m k x.2.2))
    rw [hN,bottFunction_apply] at h
    exact h.symm
  have h₂ (r : ℝ) : deformationStageZero m z₀ (r,(leftPart m k x.2.1,leftPart m k x.2.2))=
      g r • spinOperatorEquiv m (CStarMatrix.ofMatrix fun i j => evaluationZero (M i j)
        (leftPart m k x.2.2,(2*Real.pi)⁻¹ • leftPart m k x.2.1)) :=
    deformationStageZero_scalar g M z₀ hz (r,(leftPart m k x.2.1,leftPart m k x.2.2))
  refine (deformationStageZero_stageProduct_apply M N x).trans (Eq.trans
    (congrArg (splitSpinHom m k) ?_)
    (stageTransition_value _ x _ _ (splitStageCoordinates_value x)).symm)
  refine (congrArg (fun T : SpinOps k => firstTensor (Bost.Amenable.Fock m)
    (Bost.Amenable.Fock k) (spinOperatorEquiv m (CStarMatrix.ofMatrix fun i j =>
      evaluationZero (M i j) (leftPart m k x.2.2,(2*Real.pi)⁻¹ • leftPart m k x.2.1)))*
    secondTensor (Bost.Amenable.Fock m) (Bost.Amenable.Fock k) T) h₁).trans ?_
  refine (splitSpectralEval_smul (m:=m) (n:=k)
    ((x.1,(rightPart m k x.2.1,rightPart m k x.2.2)),
      (leftPart m k x.2.1,leftPart m k x.2.2)) _ _ _).symm.trans ?_
  exact congrArg _ (Prod.ext (h₂ _).symm (h₂ _).symm)

end Bost.Amenable.HigsonKasparov
