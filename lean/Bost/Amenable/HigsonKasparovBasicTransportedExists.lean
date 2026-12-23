module

public import Bost.Amenable.HigsonKasparovBasicGeometry
public import Bost.Amenable.HigsonKasparovBasicTransport
public import Bost.Amenable.HigsonKasparovStageProductLimit
public import Bost.Amenable.HigsonKasparovStageFiber
public import Bost.Amenable.HigsonKasparovBasicSection

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open FockSpace TensorHilbert Deformation ContinuousField Bost.Analytic

attribute [local irreducible] finiteAffineDim finiteAffineComplementDim

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

theorem exists_transported {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P Q : FiniteAffineStage H) (hPQ : P ≤ Q) (g : C₀(ℝ,ℂ))
    (M : CStarMatrix (StageMatrixIndex (finiteAffineDim H P))
      (StageMatrixIndex (finiteAffineDim H P))
      (DeformationAlgebra (RealVec (finiteAffineDim H P))))
    (z₀ : StageDeformation P) (hz₀ : ∀ t i j,z₀ t i j=g t • M i j) :
    ∃ y : StageDeformation Q,
      stageZero Q y=finiteAffineTransition hPQ (stageZero P z₀) ∧
      ∀ (a : Time) (t : ℝ),spinRep Q (positiveTime a) (stagePositive Q a y t)=
        (blockIsometry (blockCoordinates P Q hPQ)
          ((Real.sqrt a.val)⁻¹ • adaptedToStandardCoordinates P Q hPQ 0)).conjStarAlgEquiv
          (tensorOp (spinRep P (positiveTime a) (matrixAtTime a M))
            ((stageDirac (finiteAffineComplementDim H P Q) a.val).oddTransform.fieldHom g t)) :=
  (exists_transportSection (adaptedToStandardCoordinates P Q hPQ)
      (stageProduct M (bottLift (finiteAffineComplementDim H P Q) g))).elim fun y hy =>
    ⟨y,hy.1.trans (congrArg (stageOfAffineIso (adaptedToStandardCoordinates P Q hPQ))
        (deformationStageZero_stageProduct g M z₀ hz₀ _
          (deformationStageZero_bottLift g))),
      fun a t => conj_transport_product (adaptedToStandardCoordinates P Q hPQ) a M g y t (hy.2 a t)⟩

end Bost.Amenable.HigsonKasparov
