module

public import Bost.Amenable.HigsonKasparovStageKernel
public import Bost.Amenable.HigsonKasparovStageFiber
public import Bost.Amenable.HigsonKasparovBasicGeometry
public import Bost.Amenable.HigsonKasparovBasicTransport

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open FockSpace TensorHilbert Deformation ContinuousField Bost.Analytic

attribute [local irreducible] finiteAffineDim finiteAffineComplementDim

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

theorem conj_tensorOp_eq_zero {H₁ H₂ K : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : TensorCompletion H₁ H₂ ≃ₗᵢ[ℂ] K)
    (S : H₁ →L[ℂ] H₁) (T : H₂ →L[ℂ] H₂) (hS : S = 0) :
    U.conjStarAlgEquiv (tensorOp S T) = 0 := by
  subst hS
  have h := tensorOp_sub_left (0 : H₁ →L[ℂ] H₁) 0 T
  rw [sub_self, sub_self] at h
  rw [h, map_zero]

theorem mem_stageCore_of_spinRep_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Q : FiniteAffineStage H) (y : StageDeformation Q)
    (h : ∀ t, spinRep Q (positiveTime endTime) (stagePositive Q endTime y t) = 0) :
    y ∈ stageCore Q :=
  mem_stageCore_of Q y fun t => CStarMatrix.ext fun i j => ContinuousLinearMap.ext fun v => by
    have h₁ := stagePositiveOperator_component endTime y t j i v
    have h₂ : stagePositiveOperator endTime y t = 0 :=
      (fiberUnitary Q (positiveTime endTime)).conjStarAlgEquiv.injective
        ((h t).trans (map_zero (fiberUnitary Q (positiveTime endTime)).conjStarAlgEquiv).symm)
    rw [h₂] at h₁
    exact h₁.symm

theorem mem_stageCore_of_block_formula {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P Q : FiniteAffineStage H) (hPQ : P ≤ Q)
    (g : C₀(ℝ, ℂ))
    (M : CStarMatrix (StageMatrixIndex (finiteAffineDim H P))
      (StageMatrixIndex (finiteAffineDim H P))
      (DeformationAlgebra (RealVec (finiteAffineDim H P))))
    (y : StageDeformation Q)
    (hy : ∀ (a : Time) (t : ℝ), spinRep Q (positiveTime a) (stagePositive Q a y t) =
      (blockIsometry (blockCoordinates P Q hPQ)
        ((Real.sqrt a.val)⁻¹ • adaptedToStandardCoordinates P Q hPQ 0)).conjStarAlgEquiv
        (tensorOp (spinRep P (positiveTime a) (matrixAtTime a M))
          ((stageDirac (finiteAffineComplementDim H P Q) a.val).oddTransform.fieldHom g t)))
    (hM : ∀ i j, evaluationTime endTime (M i j) = 0) : y ∈ stageCore Q :=
  mem_stageCore_of_spinRep_eq_zero Q y fun t =>
    (hy endTime t).trans (conj_tensorOp_eq_zero _ _ _
      ((congrArg (spinRep P (positiveTime endTime))
        (matrixAtTime_eq_zero endTime M hM)).trans (map_zero _)))

end Bost.Amenable.HigsonKasparov
