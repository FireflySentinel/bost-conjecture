module

public import Bost.Amenable.HigsonKasparovDeformationTensorReal
public import Bost.Amenable.HigsonKasparovBottSectionZero
public import Bost.Amenable.HigsonKasparovStageProduct

@[expose] public noncomputable section

open Filter Topology Set ContinuousLinearMap
open scoped ZeroAtInfty TensorProduct

namespace Bost.Amenable.HigsonKasparov

open Deformation
open Schrodinger (leftPart rightPart)

variable {m k : ℕ}

theorem deformationStageZero_scalar
    (g : C₀(ℝ,ℂ))
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)))
    (z : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m))
    (hz : ∀ t i j,z t i j=g t • M i j) (x : StageSpace m) :
    deformationStageZero m z x=g x.1 •
      spinOperatorEquiv m (CStarMatrix.ofMatrix fun i j =>
        evaluationZero (M i j) (x.2.2,(2*Real.pi)⁻¹ • x.2.1)) := by
  refine (deformationStageZero_apply z x).trans (Eq.trans ?_
    (map_smul (spinOperatorEquiv m) (g x.1) _))
  refine congrArg (spinOperatorEquiv m) (CStarMatrix.ext fun i j => ?_)
  change evaluationZero (z x.1 i j) (x.2.2,(2*Real.pi)⁻¹ • x.2.1)=
    g x.1*evaluationZero (M i j) (x.2.2,(2*Real.pi)⁻¹ • x.2.1)
  rw [hz,map_smul]
  rfl

end Bost.Amenable.HigsonKasparov
