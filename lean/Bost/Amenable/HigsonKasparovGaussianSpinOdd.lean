module

public import Bost.Amenable.HigsonKasparovGaussianSpinHeat
public import Bost.Amenable.HigsonKasparovGaussianOddField

@[expose] public noncomputable section

open Bost.Analytic ContinuousLinearMap
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Deformation

local instance spinOddDeformationOrder (m : ℕ) : PartialOrder (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrder _

local instance spinOddDeformationStarOrder (m : ℕ) : StarOrderedRing (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrderedRing _

def spinPositionCoordinate (m : ℕ) (k : Fin m) :
    CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ :=
  (spinOperatorEquiv m).symm (clOp (complexPosition 0 (EuclideanSpace.single k 1)))

def spinMomentumCoordinate (m : ℕ) (k : Fin m) :
    CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ :=
  (spinOperatorEquiv m).symm (clOp (complexPosition (EuclideanSpace.single k 1) 0))

def spinHeatParityMatrix (m : ℕ) :
    CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)) :=
  CStarMatrix.ofMatrix fun i j => (spinOperatorEquiv m).symm (spinParity m) i j •
    weightedMehlerElement ((m:ℝ)-2*j.card)

def spinHeatOddCoordinate (m : ℕ) (k : Fin m) (i j : StageMatrixIndex m) :
    DeformationAlgebra (RealVec m) :=
  spinPositionCoordinate m k i j • mehlerPositionLinearElement (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin m => ℝ) k) +
    ((-Complex.I)*spinMomentumCoordinate m k i j) •
      mehlerDirectionalElement (EuclideanSpace.single k 1)

def spinHeatOddMatrix (m : ℕ) :
    CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)) :=
  CStarMatrix.ofMatrix fun i j => ∑ k : Fin m, weightedDeformationElement
    (spinHeatOddCoordinate m k i j) ((m:ℝ)-2*j.card)

def suspendedSpinOddHeat (m : ℕ) : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m) :=
  scalarCoefficientSection (linearGaussianC0 (ContinuousLinearMap.id ℝ ℝ) 1 zero_lt_one)
    (spinHeatParityMatrix m) +
  scalarCoefficientSection (gaussianC0 (E:=ℝ) 1 zero_lt_one) (spinHeatOddMatrix m)

end Bost.Amenable.HigsonKasparov
