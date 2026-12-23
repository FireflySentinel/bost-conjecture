module

public import Bost.Almost.InducedCycle
public import Bost.Almost.InducedPathCoefficients
public import Bost.Almost.InducedAverageIntertwine

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap MeasureTheory MeasureTheory.Measure
open scoped unitInterval BoundedContinuousFunction
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (K : Subgroup G)
    [MeasurableSpace K] [BorelSpace K]
    {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [TopologicalSpace.SeparableSpace B]
    {α : IsometricAction ℂ K A} {β : IsometricAction ℂ K B} [α.PreservesStar] [β.PreservesStar]
    (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G)) (P : InducedCutoffPartition K μ hK)

set_option backward.isDefEq.respectTransparency false

local instance : StarRing C(I,Induced K β) := { ContinuousMap.starAddMonoid, ContinuousMap.starMul with }
attribute [local instance] fibreAdjointableStarRing fibreAdjointableStar

variable (z : ContinuousKasparovCycle α (sectionAction (J := I) β))
    (hZ : star z.operator=z.operator)

def inducedPathCycle : ContinuousKasparovCycle (inducedAction K α) (sectionAction (J := I) (inducedAction K β)) :=
  ContinuousKasparovCycle.changeCoefficients (inducedPathCoefficientEquiv K)
    (inducedPathCoefficientEquiv_equivariant K) (inducedCycle K z μ hK P hZ)

variable {z} {t : I} {c : ContinuousKasparovCycle α β} (hC : star c.operator=c.operator)
    (e : KasparovFiberEvaluation z.toKasparovCycle t c.toKasparovCycle)

local notation "U" => inducedPathCycle K μ hK P z hZ
local notation "W" => inducedCycle K c μ hK P hC
local notation "T" => inducedSectionMap K z.E c.E e.map e.action

local instance : z.E.StronglyContinuous := z.continuous_module
local instance : c.E.StronglyContinuous := c.continuous_module

def inducedFibreEvaluation : KasparovFiberEvaluation (U).toKasparovCycle t (W).toKasparovCycle where
  map := T
  dense := inducedSectionMap_dense K z.E c.E e.map e.action μ hK e.dense
  right x a := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    change e.map (z.E.hilbert.right ((continuousToInducedPath K a:G →ᵇ C(I,B)) g) (x.val g)) =
      c.E.hilbert.right ((a t:G →ᵇ B) g) (e.map (x.val g))
    rw [e.right,continuousToInducedPath_apply]
  inner x y := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    change c.E.hilbert.inner (e.map (x.val g)) (e.map (y.val g)) = z.E.hilbert.inner (x.val g) (y.val g) t
    exact e.inner _ _
  action g x := Subtype.ext (BoundedContinuousFunction.ext fun y => rfl)
  grading x := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    exact e.grading (x.val g)
  representation a x := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    exact e.representation ((a:G →ᵇ A) g) (x.val g)
  operator x := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    change e.map (inducedAverageCLM K z.E μ hK P z.operator.val g (x.val g)) =
      inducedAverageCLM K c.E μ hK P c.operator.val g (e.map (x.val g))
    exact inducedAverage_intertwine K z.E c.E μ hK P e.map e.action
      z.operator.val c.operator.val e.operator g (x.val g)

def inducedSelfAdjointHomotopy {c d : ContinuousKasparovCycle α β} (hcd : ContinuousKasparovHomotopy c d)
    (hc : star c.operator=c.operator) (hd : star d.operator=d.operator)
    (hp : star hcd.pathCycle.operator=hcd.pathCycle.operator) :
    ContinuousKasparovHomotopy (inducedCycle K c μ hK P hc) (inducedCycle K d μ hK P hd) where
  pathCycle := inducedPathCycle K μ hK P hcd.pathCycle hp
  start := inducedFibreEvaluation K μ hK P hp hc hcd.start
  finish := inducedFibreEvaluation K μ hK P hp hd hcd.finish

end Bost.Lafforgue.Dirac
