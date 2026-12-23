module

public import Bost.LocallyCompact.KasparovDirectSum
public import Bost.LocallyCompact.KasparovContinuousOperatorPath
public import Bost.Analytic.SeparablePathCoefficients
public import Bost.Analytic.KasparovPathPointwiseOrder

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap
open scoped unitInterval CStarAlgebra

namespace Bost.Analytic.KasparovFiberEvaluation

variable {G A B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {t : I}
    {P Q : KasparovCycle α (sectionAction (J := I) β)} {c d : KasparovCycle α β}
    (e : KasparovFiberEvaluation P t c) (f : KasparovFiberEvaluation Q t d)

local instance directSumPathStarOrder : StarOrderedRing C(I,B) := pathCoefficientsPointwiseStarOrdered
local instance directSumPathSeparable : SeparableSpace C(I,B) := separableSpace_pathCoefficients

local notation "U" => HilbertModule.directSum P.E.hilbert Q.E.hilbert
local notation "V" => HilbertModule.directSum c.E.hilbert d.E.hilbert
local notation "C₁" => HilbertModule.directSumCoordinates P.E.hilbert Q.E.hilbert
local notation "C₂" => HilbertModule.directSumCoordinates c.E.hilbert d.E.hilbert


def diagonalEvaluationMap : (U).V →L[ℂ] (V).V :=
  let L := WithCStarModule.equivL ℂ (A := (C(I,B))ᵐᵒᵖ) (E := P.E.hilbert.V × Q.E.hilbert.V)
  let R := WithCStarModule.equivL ℂ (A := Bᵐᵒᵖ) (E := c.E.hilbert.V × d.E.hilbert.V)
  R.symm.toContinuousLinearMap.comp ((e.map.prodMap f.map).comp L.toContinuousLinearMap)

omit [TopologicalSpace G] [SeparableSpace B] in
private theorem diagonalEvaluationMap_apply (x : (U).V) :
    diagonalEvaluationMap e f x = (C₂).symm (e.map ((C₁) x).1,f.map ((C₁) x).2) := rfl

omit [TopologicalSpace G] [SeparableSpace B] in
theorem diagonalEvaluationMap_dense : DenseRange (diagonalEvaluationMap e f) := by
  have h : DenseRange (Prod.map e.map f.map) := e.dense.prodMap f.dense
  have h' := h.comp (C₁).surjective.denseRange ((e.map.prodMap f.map).continuous)
  exact ((C₂).symm.surjective.denseRange.comp h'
    (c.E.hilbert.continuous_directSumCoordinates_symm d.E.hilbert))

def diagonalEvaluation : KasparovFiberEvaluation (P.diagonalCycle Q) t (c.diagonalCycle d) where
  map := diagonalEvaluationMap e f
  dense := diagonalEvaluationMap_dense e f
  right x b := by
    apply (C₂).injective
    change (e.map (P.E.hilbert.right b ((C₁) x).1),f.map (Q.E.hilbert.right b ((C₁) x).2)) =
      (c.E.hilbert.right (b t) (e.map ((C₁) x).1),d.E.hilbert.right (b t) (f.map ((C₁) x).2))
    rw [e.right,f.right]
  inner x y := by
    change c.E.hilbert.inner (e.map ((C₁) x).1) (e.map ((C₁) y).1)+
      d.E.hilbert.inner (f.map ((C₁) x).2) (f.map ((C₁) y).2) =
      P.E.hilbert.inner ((C₁) x).1 ((C₁) y).1 t + Q.E.hilbert.inner ((C₁) x).2 ((C₁) y).2 t
    rw [e.inner,f.inner]
  action g x := by
    apply (C₂).injective
    change (e.map (P.E.act g ((C₁) x).1),f.map (Q.E.act g ((C₁) x).2)) =
      (c.E.act g (e.map ((C₁) x).1),d.E.act g (f.map ((C₁) x).2))
    rw [e.action,f.action]
  grading x := by
    apply (C₂).injective
    change (e.map (P.grading.val ((C₁) x).1),f.map (Q.grading.val ((C₁) x).2)) =
      (c.grading.val (e.map ((C₁) x).1),d.grading.val (f.map ((C₁) x).2))
    rw [e.grading,f.grading]
  representation a x := by
    apply (C₂).injective
    change (e.map (P.representation a ((C₁) x).1),f.map (Q.representation a ((C₁) x).2)) =
      (c.representation a (e.map ((C₁) x).1),d.representation a (f.map ((C₁) x).2))
    rw [e.representation,f.representation]
  operator x := by
    apply (C₂).injective
    change (e.map (P.operator.val ((C₁) x).1),f.map (Q.operator.val ((C₁) x).2)) =
      (c.operator.val (e.map ((C₁) x).1),d.operator.val (f.map ((C₁) x).2))
    rw [e.operator,f.operator]

end Bost.Analytic.KasparovFiberEvaluation

namespace Bost.Analytic.ContinuousKasparovHomotopy

variable {G A B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    {c c' d d' : ContinuousKasparovCycle α β}

local instance directSumPathStarOrder : StarOrderedRing C(I,B) := pathCoefficientsPointwiseStarOrdered
local instance directSumPathSeparable : SeparableSpace C(I,B) := separableSpace_pathCoefficients

def constantHomotopy (c : ContinuousKasparovCycle α β) : ContinuousKasparovHomotopy c c := by
  let F := c.toKasparovCycle.operatorPoint
  let h : Path F F := Path.refl F
  have hC : ∀ a, Continuous fun z : G × I =>
      (c.E.translateMap z.1 (h z.2).val.val-(h z.2).val.val)*c.representation a :=
    fun a => (c.continuous_equivariance_defect a).comp continuous_fst
  let P := c.realizeContinuousOperatorPath h hC
  refine ⟨P,?_,?_⟩
  · have h₀ := c.toKasparovCycle.realizeOperatorEvaluation h 0
    change KasparovFiberEvaluation (c.toKasparovCycle.realizeOperatorHomotopy h) 0 c.toKasparovCycle
    simpa only [show h 0=c.toKasparovCycle.operatorPoint from rfl,KasparovCycle.ofOperator_operatorPoint] using h₀
  · have h₁ := c.toKasparovCycle.realizeOperatorEvaluation h 1
    change KasparovFiberEvaluation (c.toKasparovCycle.realizeOperatorHomotopy h) 1 c.toKasparovCycle
    simpa only [show h 1=c.toKasparovCycle.operatorPoint from rfl,KasparovCycle.ofOperator_operatorPoint] using h₁

def diagonalHomotopy (h : ContinuousKasparovHomotopy c c') (k : ContinuousKasparovHomotopy d d') :
    ContinuousKasparovHomotopy (c.diagonalCycle d) (c'.diagonalCycle d') where
  pathCycle := h.pathCycle.diagonalCycle k.pathCycle
  start := h.start.diagonalEvaluation k.start
  finish := h.finish.diagonalEvaluation k.finish

end Bost.Analytic.ContinuousKasparovHomotopy
