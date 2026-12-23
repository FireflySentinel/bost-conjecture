module

public import Bost.Analytic.GradedHomotopy
public import Bost.Analytic.GradedExteriorCycle
public import Bost.Analytic.KasparovHomotopy

@[expose] public noncomputable section

open Bost.Analytic ContinuousLinearMap
open scoped unitInterval

namespace Bost.Analytic.GradingTransport

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  (κ : CoefficientGrading α) (κB : CoefficientGrading β)
  {P : ContinuousKasparovCycle α (sectionAction (J := I) β)} {c : ContinuousKasparovCycle α β}
  (jP : GradingTransport P κ (κB.sectionGrading (J := I))) (jc : GradingTransport c κ κB)
  (t : I) (ev : KasparovFiberEvaluation P.toKasparovCycle t c.toKasparovCycle)

local notation "ΓP" => gradingProjection P.grading
local notation "Γc" => gradingProjection c.grading

private theorem eval_projection (x : P.E.hilbert.V) : ev.map ((ΓP).val x) = (Γc).val (ev.map x) := by
  rw [gradingProjection_apply,gradingProjection_apply,map_smul,map_add,ev.grading]

variable (hJ : ∀ x : P.E.hilbert.V, ev.map (jP.J x) = jc.J (ev.map x))

include hJ in
def fiberEvaluation : GradedFiberEvaluation (gradedExteriorCycle P κ (κB.sectionGrading (J := I)) jP) t
    (gradedExteriorCycle c κ κB jc) where
  map := ev.map
  dense := ev.dense
  right := ev.right
  inner := ev.inner
  action := ev.action
  grading x := by
    change P.E.hilbert.V at x
    change ev.map (P.grading.val (jP.J x)) = c.grading.val (jc.J (ev.map x))
    rw [ev.grading,hJ]
  representation a x := by
    change P.E.hilbert.V at x
    change ev.map ((ΓP).val (P.representation a x) +
      (P.representation (κ.grade a) x - (ΓP).val (P.representation (κ.grade a) x))) =
      (Γc).val (c.representation a (ev.map x)) +
        (c.representation (κ.grade a) (ev.map x) - (Γc).val (c.representation (κ.grade a) (ev.map x)))
    rw [map_add,map_sub,eval_projection,eval_projection,ev.representation,ev.representation]
  operator := ev.operator

end Bost.Analytic.GradingTransport

