module

public import Bost.KK.Excision.Endpoint
public import Bost.KK.Excision.Perturb

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory
open scoped Matrix.Norms.L2Operator unitInterval

namespace Bost.KK.Excision

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (J : Obj.{u} ℂ G)

def bottOperatorAt (t : I) : (BottCycle.bottCycle J).E.hilbert.adjointable :=
  frameOperator J (arcFrame t)

theorem bottOperatorAt_admissible (t : I) :
    (BottCycle.bottCycle J).toKasparovCycle.admissibleOperator (bottOperatorAt J t) :=
  frame_admissible J (arcFrame t)

theorem bottOperatorAt_invariant (t : I) (g : G) :
    (BottCycle.bottCycle J).E.translateMap g (bottOperatorAt J t).val = (bottOperatorAt J t).val :=
  frameOperator_invariant J (arcFrame t) g

theorem bottOperatorAt_zero : bottOperatorAt J 0 = (BottCycle.bottCycle J).operator :=
  Subtype.ext (frameOperator_arc_zero_val J)

theorem continuous_bottOperatorAt : Continuous (bottOperatorAt J) :=
  (continuous_frameOperator_arc J).subtype_mk _

def bottPath : Path (BottCycle.bottCycle J).toKasparovCycle.operatorPoint
    ⟨bottOperatorAt J 1, bottOperatorAt_admissible J 1⟩ where
  toFun t := ⟨bottOperatorAt J t, bottOperatorAt_admissible J t⟩
  continuous_toFun := (continuous_bottOperatorAt J).subtype_mk _
  source' := Subtype.ext (bottOperatorAt_zero J)
  target' := rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem cls_bott_frame :
    cls (BottCycle.bottCycle J) = cls (invariantOp (BottCycle.bottCycle J) (bottOperatorAt J 1)
      (bottOperatorAt_admissible J 1) (bottOperatorAt_invariant J 1)) :=
  cls_eq_of_operatorPath (BottCycle.bottCycle J) ⟨_, bottOperatorAt_admissible J 1⟩ (bottPath J)
    (fun t g => bottOperatorAt_invariant J t g) (bottOperatorAt_invariant J 1)

end Bost.KK.Excision
