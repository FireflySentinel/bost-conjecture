module

public import Bost.KK.Excision.Bott
public import Bost.KK.Excision.Arc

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

theorem dist_frameAt_arc (s t : I) (x : openCube 8) :
    ‖(frameAt J (arcFrame s) x).val - (frameAt J (arcFrame t) x).val‖ ≤
      20 * |(s : ℝ) - t| := by
  have h : (frameAt J (arcFrame s) x).val - (frameAt J (arcFrame t) x).val =
      (BottCycle.matrixAmp J (cliffLinear ℂ ((arcFrame s).w x) -
        cliffLinear ℂ ((arcFrame t).w x))).val :=
    congrArg Subtype.val (map_sub (BottCycle.matrixAmp J)
      (cliffLinear ℂ ((arcFrame s).w x)) (cliffLinear ℂ ((arcFrame t).w x))).symm
  rw [h]
  exact (BottCycle.matrixAmp_norm_le J _).trans (dist_cliffLinear_arc s t x)

theorem dist_field_arc (s t : I) :
    ‖Suspension.field (frameBounded J (arcFrame s)) -
      Suspension.field (frameBounded J (arcFrame t))‖ ≤ 20 * |(s : ℝ) - t| := by
  have h : Suspension.field (frameBounded J (arcFrame s)) -
      Suspension.field (frameBounded J (arcFrame t)) =
      Suspension.field (frameBounded J (arcFrame s) - frameBounded J (arcFrame t)) :=
    (map_sub Suspension.fieldCLM (frameBounded J (arcFrame s))
      (frameBounded J (arcFrame t))).symm
  rw [h]
  refine (Suspension.norm_field_le _).trans
    ((BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_)
  exact dist_frameAt_arc J s t x

end Bost.KK.Excision
