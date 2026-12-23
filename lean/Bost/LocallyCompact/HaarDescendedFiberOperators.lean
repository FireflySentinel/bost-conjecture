module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarCanonicalDescentFormulas
public import Bost.LocallyCompact.HaarKasparovFiberOperator
public import Bost.LocallyCompact.HaarKasparovReducedFiber
public import Bost.LocallyCompact.HaarDescendedPathCycle

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped unitInterval Bost.LocallyCompact

namespace Bost.Analytic

def IntertwinesAdjointables {B C : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    {M : HilbertModule ℂ B} {N : HilbertModule ℂ C} (F : M.V →L[ℂ] N.V) (U : M.adjointable)
    (V : N.adjointable) : Prop :=
  ∀ x : M.V, F (U.val x) = V.val (F x)

theorem intertwinesAdjointables_of_transfer {B C S W : Type*} [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] {M : HilbertModule ℂ B} {N : HilbertModule ℂ C} {F : M.V →L[ℂ] N.V}
    {j : S → M.V} {k : W → N.V} {φ : S → W} (ht : TransfersIntertwiners F j k φ) (U : M.adjointable)
    (V : N.adjointable) (s : S → S) (t : W → W) (hs : ∀ y, U.val (j y) = j (s y))
    (htv : ∀ y, V.val (k y) = k (t y)) (h : ∀ y, φ (s y) = t (φ y)) : IntertwinesAdjointables F U V :=
  ht U.val V.val s t hs htv h

end Bost.Analytic

namespace Bost.Analytic.KasparovFiberEvaluation

open LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    {P : ContinuousKasparovCycle α (sectionAction (J := I) β)} {t : I} {c : ContinuousKasparovCycle α β}
    (e : KasparovFiberEvaluation P.toKasparovCycle t c.toKasparovCycle)
    [P.E.StronglyContinuous] [c.E.StronglyContinuous]
    [NormedSpace ℝ P.E.hilbert.V] [IsScalarTower ℝ ℂ P.E.hilbert.V]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (hP : Continuous fun g : G => P.E.translate g P.operator)
    (hc : Continuous fun g : G => c.E.translate g c.operator)

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


attribute [local instance] reducedFiberPathOrder reducedFiberPathStarOrder
attribute [local instance] reducedFiberSourceCStar reducedFiberTargetCStar
local instance : SeparableSpace C(I, B) := separableSpace_pathCoefficients

local instance cstarRing_starSubalgebra {D : Type*} [NonUnitalCStarAlgebra D]
    (S : NonUnitalStarSubalgebra ℂ D) : CStarRing ↥S :=
  ⟨fun x => CStarRing.norm_mul_self_le x.val⟩

local notation "D" => P.haarUniversalOrdinaryKasparovCycle μ hP
local notation "D₀" => c.haarUniversalOrdinaryKasparovCycle μ hc
local notation "M₀" => EquivariantHilbertModule.haarCanonicalRectangularModule P.E μ
local notation "N₀" => EquivariantHilbertModule.haarCanonicalRectangularModule c.E μ
local notation "F" => e.haarReducedFiberEvaluation μ

set_option backward.isDefEq.respectTransparency false

omit [PartialOrder A] [StarOrderedRing A] [SeparableSpace B] [α.PreservesStar] [α.StronglyContinuous] in
theorem haarReducedFiberEvaluation_intertwines_descended
    (T : P.E.hilbert.adjointable) (T' : c.E.hilbert.adjointable)
    (hT : Continuous fun g : G => P.E.translate g T) (hT' : Continuous fun g : G => c.E.translate g T')
    (h : ∀ y, e.haarL1Map μ (T.val.compLpL 1 μ y) = T'.val.compLpL 1 μ (e.haarL1Map μ y)) :
    IntertwinesAdjointables (M := (M₀)) (N := (N₀)) (F)
      (P.E.haarCanonicalDescendedAdjointable μ T hT) (c.E.haarCanonicalDescendedAdjointable μ T' hT') :=
  intertwinesAdjointables_of_transfer (e.haarReducedFiberEvaluation_intertwines_of_L1 μ) _ _
    (T.val.compLpL 1 μ) (T'.val.compLpL 1 μ) (P.E.haarCanonicalDescendedAdjointable_apply_haar μ T hT)
    (c.E.haarCanonicalDescendedAdjointable_apply_haar μ T' hT') h

end Bost.Analytic.KasparovFiberEvaluation
