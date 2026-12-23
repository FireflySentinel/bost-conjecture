module

public import Bost.Amenable.HigsonKasparovBasicTransportedExists
public import Bost.Amenable.HigsonKasparovBasicGeometry
public import Bost.Amenable.HigsonKasparovBasicTransport
public import Bost.Amenable.HigsonKasparovStageProductLimit
public import Bost.Amenable.HigsonKasparovStageFiber
public import Bost.Amenable.HigsonKasparovBasicSection
public import Bost.Amenable.HigsonKasparovStageKernel

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open FockSpace TensorHilbert Deformation ContinuousField Bost.Analytic

attribute [local irreducible] finiteAffineDim finiteAffineComplementDim

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

theorem mem_stageCore_of_transported {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Q : FiniteAffineStage H) (y : StageDeformation Q)
    (h : ∀ t,spinRep Q (positiveTime endTime) (stagePositive Q endTime y t)=0) :
    y ∈ stageCore Q :=
  mem_stageCore_of Q y fun t => CStarMatrix.ext fun i j => ContinuousLinearMap.ext fun v => by
    have h₁ := stagePositiveOperator_component endTime y t j i v
    have h₂ : stagePositiveOperator endTime y t=0 :=
      (fiberUnitary Q (positiveTime endTime)).conjStarAlgEquiv.injective
        ((h t).trans (map_zero (fiberUnitary Q (positiveTime endTime)).conjStarAlgEquiv).symm)
    rw [h₂] at h₁
    exact h₁.symm

theorem stagePositive_of_scalar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : FiniteAffineStage H) (a : Time) (f : C₀(ℝ,ℂ))
    (M : CStarMatrix (StageMatrixIndex (finiteAffineDim H P))
      (StageMatrixIndex (finiteAffineDim H P))
      (DeformationAlgebra (RealVec (finiteAffineDim H P))))
    (z : StageDeformation P) (hz : ∀ t i j,z t i j=f t • M i j) :
    stagePositive P a z=scalarCoefficientSection (𝕜:=ℂ) f (matrixAtTime a M) :=
  ZeroAtInftyContinuousMap.ext fun t => stagePositiveOperator_scalar a f M z hz t

theorem norm_matrixAtTime_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : FiniteAffineStage H)
    (M : CStarMatrix (StageMatrixIndex (finiteAffineDim H P))
      (StageMatrixIndex (finiteAffineDim H P))
      (DeformationAlgebra (RealVec (finiteAffineDim H P))))
    (a : Time) :
    ‖matrixAtTime a M‖ ≤ ‖(scalarCoefficientSection (𝕜:=ℂ) gaussianEvenGenerator M :
      StageDeformation P)‖ := by
  have h₁ : stagePositive P a (scalarCoefficientSection (𝕜:=ℂ) gaussianEvenGenerator M) 0=
      matrixAtTime a M := by
    refine (congrArg (fun s => s 0) (stagePositive_of_scalar P a gaussianEvenGenerator M
      (scalarCoefficientSection (𝕜:=ℂ) gaussianEvenGenerator M) fun _ _ _ => rfl)).trans ?_
    change gaussianEvenGenerator 0 • matrixAtTime a M=_
    rw [gaussianEvenGenerator_value,zero_pow two_ne_zero,neg_zero,Real.exp_zero,
      Complex.ofReal_one,one_smul]
  rw [← h₁]
  have h₂ := (stagePositive P a
    (scalarCoefficientSection (𝕜:=ℂ) gaussianEvenGenerator M)).toBCF.norm_coe_le_norm 0
  rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h₂
  exact h₂.trans (NonUnitalStarAlgHom.norm_apply_le (stagePositive P a) _)

end Bost.Amenable.HigsonKasparov
