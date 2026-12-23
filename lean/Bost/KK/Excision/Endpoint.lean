module

public import Bost.KK.Excision.Path

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped Matrix.Norms.L2Operator unitInterval ZeroAtInfty

namespace Bost.KK.Excision

open Analytic Statement Criterion Criterion.Universal BottMatrix BottClifford BottCycle

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (J : Obj.{u} ℂ G)

local instance : Fact (IsCStar ℂ J.alg.carrier) := ⟨J.admissible.2.1⟩

local instance : StarRing (HilbertTensor.hilb (𝕜 := ℂ)
    (selfHilbertModule (𝕜 := ℂ) (B := J.alg.carrier))
    (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _

theorem frameOperator_arc_zero_val :
    (frameOperator J (arcFrame 0)).val = (BottCycle.operator J).val := by
  refine ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => ?_
  change (BottCycle.matrixAmp J (cliffLinear ℂ ((arcFrame 0).w x))).val (v x) =
    (BottCycle.matrixAmp J (BottRadial.cubeBounded ℂ x)).val (v x)
  rw [arcFrame_zero]

theorem continuous_frameOperator_arc :
    Continuous fun t => (frameOperator J (arcFrame t)).val := by
  refine (LipschitzWith.of_dist_le_mul (K := 20) fun s t => ?_).continuous
  rw [dist_eq_norm]
  exact dist_field_arc J s t

end Bost.KK.Excision
