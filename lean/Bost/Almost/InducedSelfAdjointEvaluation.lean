module

public import Bost.Almost.InducedNormalization

@[expose] public section

noncomputable section
open scoped unitInterval
open Set Filter Topology ContinuousLinearMap
open Bost.Analytic

namespace Bost.Analytic.KasparovFiberEvaluation

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    {z : ContinuousKasparovCycle α (sectionAction (J := I) β)} {t : I}
    {c : ContinuousKasparovCycle α β} (e : KasparovFiberEvaluation z.toKasparovCycle t c.toKasparovCycle)

local instance evaluationPathStarRing : StarRing z.E.hilbert.adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable z.E.hilbert

local instance evaluationPathStar : Star z.E.hilbert.adjointable :=
  (evaluationPathStarRing (z := z)).toStar

local instance evaluationFibreStarRing : StarRing c.E.hilbert.adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable c.E.hilbert

local instance evaluationFibreStar : Star c.E.hilbert.adjointable :=
  (evaluationFibreStarRing (c := c)).toStar

set_option backward.isDefEq.respectTransparency false

omit [IsTopologicalGroup G] in
theorem intertwine_star_operator (x : z.E.hilbert.V) : e.map ((star z.operator).val x) = (star c.operator).val (e.map x) := by
  apply c.E.hilbert.eq_of_inner_eq
  intro y
  let S : Set c.E.hilbert.V := {v | c.E.hilbert.inner v (e.map ((star z.operator).val x)) =
    c.E.hilbert.inner v ((star c.operator).val (e.map x))}
  have hS : IsClosed S := isClosed_eq
    ((c.E.hilbert.continuous_pairing.comp (continuous_id.prodMk continuous_const)))
    ((c.E.hilbert.continuous_pairing.comp (continuous_id.prodMk continuous_const)))
  have h : range e.map ⊆ S := by
    rintro _ ⟨v,rfl⟩
    change c.E.hilbert.inner (e.map v) (e.map ((star z.operator).val x)) =
      c.E.hilbert.inner (e.map v) ((star c.operator).val (e.map x))
    rw [e.inner,← z.E.hilbert.isAdjoint_star z.operator,← e.inner,e.operator,c.E.hilbert.isAdjoint_star]
  exact closure_minimal h hS (e.dense y)

theorem intertwine_selfAdjoint_operator (x : z.E.hilbert.V) :
    e.map (z.localSelfAdjointCycle.operator.val x) = c.localSelfAdjointCycle.operator.val (e.map x) := by
  change e.map (z.toKasparovCycle.selfAdjointCycle.operator.val x) = c.toKasparovCycle.selfAdjointCycle.operator.val (e.map x)
  rw [z.toKasparovCycle.selfAdjointCycle_operator_eq,c.toKasparovCycle.selfAdjointCycle_operator_eq]
  change e.map (((1/2:ℝ):ℂ) • (z.operator.val x+(star z.operator).val x)) =
    ((1/2:ℝ):ℂ) • (c.operator.val (e.map x)+(star c.operator).val (e.map x))
  rw [map_smul,map_add,e.operator,e.intertwine_star_operator]

def selfAdjointEvaluation : KasparovFiberEvaluation z.localSelfAdjointCycle.toKasparovCycle t c.localSelfAdjointCycle.toKasparovCycle where
  map := e.map
  dense := e.dense
  right := e.right
  inner := e.inner
  action := e.action
  grading := e.grading
  representation := e.representation
  operator := e.intertwine_selfAdjoint_operator

end Bost.Analytic.KasparovFiberEvaluation

namespace Bost.Analytic.ContinuousKasparovHomotopy

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    {c d : ContinuousKasparovCycle α β} (P : ContinuousKasparovHomotopy c d)

def localSelfAdjointHomotopy : ContinuousKasparovHomotopy c.localSelfAdjointCycle d.localSelfAdjointCycle where
  pathCycle := P.pathCycle.localSelfAdjointCycle
  start := P.start.selfAdjointEvaluation
  finish := P.finish.selfAdjointEvaluation

end Bost.Analytic.ContinuousKasparovHomotopy
