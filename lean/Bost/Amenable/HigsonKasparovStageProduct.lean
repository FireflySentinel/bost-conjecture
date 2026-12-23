module

public import Bost.Amenable.HigsonKasparovDeformationTensorReal
public import Bost.Amenable.HigsonKasparovBottSectionZero
public import Bost.Amenable.HigsonKasparovStageProductSpin

@[expose] public noncomputable section

open Filter Topology Set ContinuousLinearMap
open scoped ZeroAtInfty TensorProduct

namespace Bost.Amenable.HigsonKasparov

open Deformation
open Schrodinger (leftPart rightPart)

variable {m k : ℕ}

def stageProductMatrix
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (N : CStarMatrix (StageMatrixIndex k) (StageMatrixIndex k) (DeformationAlgebra (RealVec k))) :
    CStarMatrix (StageMatrixIndex (m+k)) (StageMatrixIndex (m+k))
      (DeformationAlgebra (RealVec (m+k))) :=
  CStarMatrix.ofMatrix fun i j => deformationTensor (realSplitting m k)
    (M ((fockIndexJoin m k).symm i).1 ((fockIndexJoin m k).symm j).1)
    (N ((fockIndexJoin m k).symm i).2 ((fockIndexJoin m k).symm j).2)

theorem stageProductMatrix_zero
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m))) :
    stageProductMatrix (k:=k) M 0=0 :=
  CStarMatrix.ext fun i j => map_zero (deformationTensor (realSplitting m k)
    (M ((fockIndexJoin m k).symm i).1 ((fockIndexJoin m k).symm j).1))

theorem continuous_stageProductMatrix
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m))) :
    Continuous (stageProductMatrix (k:=k) M) := by
  refine CStarMatrix.ofMatrixL.continuous.comp (continuous_pi fun i => continuous_pi fun j => ?_)
  refine (deformationTensor (realSplitting m k)
    (M ((fockIndexJoin m k).symm i).1 ((fockIndexJoin m k).symm j).1)).continuous.comp ?_
  exact (continuous_apply ((fockIndexJoin m k).symm j).2).comp
    ((continuous_apply ((fockIndexJoin m k).symm i).2).comp
      (CStarMatrix.ofMatrixL (A:=DeformationAlgebra (RealVec k)) (m:=StageMatrixIndex k)
        (n:=StageMatrixIndex k)).symm.continuous)

def stageProduct
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (N : SuspendedMatrixDeformation (StageMatrixIndex k) (RealVec k)) :
    SuspendedMatrixDeformation (StageMatrixIndex (m+k)) (RealVec (m+k)) where
  toFun t := stageProductMatrix M (N t)
  continuous_toFun := (continuous_stageProductMatrix M).comp N.continuous
  zero_at_infty' := by
    have h := ((continuous_stageProductMatrix (k:=k) M).tendsto 0).comp N.zero_at_infty'
    rwa [stageProductMatrix_zero] at h

theorem stageProduct_end_zero
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (N : SuspendedMatrixDeformation (StageMatrixIndex k) (RealVec k)) (a : Time)
    (hM : ∀ i j,evaluationTime a (M i j)=0) :
    suspendedMatrixEvaluateAt (I:=StageMatrixIndex (m+k)) (E:=RealVec (m+k)) a
      (stageProduct M N)=0 := by
  refine ZeroAtInftyContinuousMap.ext fun t => CStarMatrix.ext fun i j => ?_
  change evaluationTime a (deformationTensor (realSplitting m k)
    (M ((fockIndexJoin m k).symm i).1 ((fockIndexJoin m k).symm j).1)
    (N t ((fockIndexJoin m k).symm i).2 ((fockIndexJoin m k).symm j).2))=0
  rw [evaluationTime_deformationTensor,hM]
  exact map_zero ((operatorTensorCLM (realSplitting m k)).flip _)

theorem evaluationZero_stageProduct
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (N : SuspendedMatrixDeformation (StageMatrixIndex k) (RealVec k)) (t : ℝ)
    (i j : StageMatrixIndex (m+k)) (u v : RealVec (m+k)) :
    evaluationZero (stageProduct M N t i j) (u,v)=
      evaluationZero (M ((fockIndexJoin m k).symm i).1 ((fockIndexJoin m k).symm j).1)
          (leftPart m k u,leftPart m k v)*
        evaluationZero (N t ((fockIndexJoin m k).symm i).2 ((fockIndexJoin m k).symm j).2)
          (rightPart m k u,rightPart m k v) :=
  evaluationZero_deformationTensor_realSplitting m k _ _ u v

theorem stageProduct_phase
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (N : SuspendedMatrixDeformation (StageMatrixIndex k) (RealVec k)) (x : StageSpace (m+k)) :
    (CStarMatrix.ofMatrix fun i j => evaluationZero (stageProduct M N x.1 i j)
        (x.2.2,(2*Real.pi)⁻¹ • x.2.1) :
      CStarMatrix (StageMatrixIndex (m+k)) (StageMatrixIndex (m+k)) ℂ)=
    CStarMatrix.ofMatrix fun i j =>
      evaluationZero (M ((fockIndexJoin m k).symm i).1 ((fockIndexJoin m k).symm j).1)
          (leftPart m k x.2.2,(2*Real.pi)⁻¹ • leftPart m k x.2.1)*
        evaluationZero (N x.1 ((fockIndexJoin m k).symm i).2 ((fockIndexJoin m k).symm j).2)
          (rightPart m k x.2.2,(2*Real.pi)⁻¹ • rightPart m k x.2.1) := by
  refine CStarMatrix.ext fun i j => ?_
  refine (evaluationZero_stageProduct M N x.1 i j x.2.2 ((2*Real.pi)⁻¹ • x.2.1)).trans ?_
  rw [map_smul,map_smul]
  rfl

end Bost.Amenable.HigsonKasparov
