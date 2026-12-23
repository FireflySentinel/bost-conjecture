module

public import Bost.Criterion.Haar.GreenTrivialK

@[expose] public noncomputable section

attribute [local irreducible] HomotopyGroup.commGroup

open CategoryTheory MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function
  TopologicalSpace
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace CStarAlgebra
  Topology ZeroAtInfty

namespace Bost.Criterion.Haar.Green

open LocallyCompact Analytic KK Statement

universe u v w

variable (C : Type w) [NonUnitalCStarAlgebra C] [SeparableSpace C]

theorem continuous_singleHom : Continuous (singleHom (A := C)) := by
  refine AddMonoidHomClass.continuous_of_bound (singleHom (A := C)) 1 fun a => ?_
  rw [one_mul]
  change ‖singleElement a‖ ≤ ‖a‖
  rw [norm_trivialCrossed, crossedValue_single]

theorem continuous_evaluationHom : Continuous (evaluationHom (A := C)) := by
  refine AddMonoidHomClass.continuous_of_bound (evaluationHom (A := C)) 1 fun a => ?_
  rw [one_mul]
  exact (norm_trivialCrossed a).ge

theorem evaluationHom_comp_singleHom :
    (evaluationHom (A := C)).comp singleHom = NonUnitalAlgHom.id ℂ C :=
  NonUnitalAlgHom.ext fun a => crossedValue_single a

theorem singleHom_comp_evaluationHom :
    (singleHom (A := C)).comp evaluationHom = NonUnitalAlgHom.id ℂ _ :=
  NonUnitalAlgHom.ext fun _ => trivialCrossed_ext (crossedValue_single _)

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

theorem singleHom_K_bijective :
    Bijective (nonUnitalKComparisonMap (singleHom (A := C)) (continuous_singleHom C) 0) :=
  (CoefficientUntwisting.nonUnitalK_equiv_of_inverse 0 singleHom evaluationHom
    (continuous_singleHom C) (continuous_evaluationHom C) (evaluationHom_comp_singleHom C)
    (singleHom_comp_evaluationHom C)).bijective

theorem evaluationHom_K_bijective :
    Bijective (nonUnitalKComparisonMap (evaluationHom (A := C)) (continuous_evaluationHom C) 0) :=
  (CoefficientUntwisting.nonUnitalK_equiv_of_inverse 0 evaluationHom singleHom
    (continuous_evaluationHom C) (continuous_singleHom C) (singleHom_comp_evaluationHom C)
    (evaluationHom_comp_singleHom C)).bijective

end Bost.Criterion.Haar.Green
