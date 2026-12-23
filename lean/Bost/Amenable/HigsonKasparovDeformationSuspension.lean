module

public import Bost.Amenable.HigsonKasparovDeformationMatrix
public import Bost.Amenable.HigsonKasparovDeformationCoefficients

@[expose] public noncomputable section

open Filter Topology Set Metric Bost.Analytic OAI.WeakPureInfiniteness
open scoped ZeroAtInfty BoundedContinuousFunction TensorProduct

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {I : Type*} [Fintype I]

local instance suspendedDeformationOrder : PartialOrder (DeformationAlgebra E) := CStarAlgebra.spectralOrder _
local instance suspendedDeformationStarOrder : StarOrderedRing (DeformationAlgebra E) :=
  CStarAlgebra.spectralOrderedRing _
local instance suspendedSymbolOrder : PartialOrder C₀(E × E,ℂ) := CStarAlgebra.spectralOrder _
local instance suspendedSymbolStarOrder : StarOrderedRing C₀(E × E,ℂ) := CStarAlgebra.spectralOrderedRing _
local instance suspendedOperatorOrder : PartialOrder (Operators E) := CStarAlgebra.spectralOrder _
local instance suspendedOperatorStarOrder : StarOrderedRing (Operators E) := CStarAlgebra.spectralOrderedRing _

abbrev SuspendedMatrixDeformation (I E : Type*) [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  C₀(ℝ,CStarMatrix I I (DeformationAlgebra E))

def suspendedMatrixEvaluateAt (t : Time) :=
  mapDeformationC0 (X:=ℝ) (matrixEvaluateAt (I:=I) (E:=E) t)

def suspendedMatrixEvaluateZero :=
  mapDeformationC0 (X:=ℝ) (matrixEvaluateZero (I:=I) (E:=E))

theorem suspendedMatrixEvaluateZero_surjective :
    Function.Surjective (suspendedMatrixEvaluateZero (I:=I) (E:=E)) :=
  mapDeformationC0_surjective _ matrixEvaluateZero_surjective

theorem norm_suspendedMatrixEvaluate_tendsto (x : SuspendedMatrixDeformation I E) :
    Tendsto (fun t : Time => ‖suspendedMatrixEvaluateAt (I:=I) (E:=E) t x‖) zeroFilter
      (𝓝 ‖suspendedMatrixEvaluateZero (I:=I) (E:=E) x‖) :=
  tendsto_norm_mapDeformationC0 (X:=ℝ) (A:=CStarMatrix I I (DeformationAlgebra E))
    (fun t => matrixEvaluateAt (I:=I) (E:=E) t) (matrixEvaluateZero (I:=I) (E:=E))
    (fun a => norm_matrixEvaluate_tendsto a) x

end Bost.Amenable.HigsonKasparov.Deformation
