module

public import Bost.LocallyCompact.HaarKasparovReducedFiberRight
public import Bost.Analytic.DenseHilbertModuleIntertwines

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped unitInterval

namespace Bost.Analytic

def TransfersIntertwiners {V W X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (F : X →L[ℂ] Y) (j : V → X) (k : W → Y) (φ : V → W) : Prop :=
  ∀ (S : X →L[ℂ] X) (T : Y →L[ℂ] Y) (s : V → V) (t : W → W), (∀ y, S (j y) = j (s y)) →
    (∀ y, T (k y) = k (t y)) → (∀ y, φ (s y) = t (φ y)) → ∀ x : X, F (S x) = T (F x)

theorem transfersIntertwiners_of_denseRange {V W X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (F : X →L[ℂ] Y) (j : V →L[ℂ] X) (k : W → Y) (φ : V → W) (hj : DenseRange j)
    (happ : ∀ v, F (j v) = k (φ v)) : TransfersIntertwiners F j k φ :=
  fun S T s _ hs ht h x => intertwines_of_denseRange j hj F S T (fun y =>
    (congrArg F (hs y)).trans ((happ (s y)).trans ((congrArg k (h y)).trans
      ((ht (φ y)).symm.trans (congrArg T (happ y).symm))))) x

end Bost.Analytic

namespace Bost.Analytic.KasparovFiberEvaluation

open LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
    {P : KasparovCycle α (sectionAction (J := I) β)} {t : I} {c : KasparovCycle α β}
    (e : KasparovFiberEvaluation P t c) [P.E.StronglyContinuous] [c.E.StronglyContinuous]
    [NormedSpace ℝ P.E.hilbert.V] [IsScalarTower ℝ ℂ P.E.hilbert.V]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

attribute [local instance] reducedFiberPathOrder reducedFiberPathStarOrder

local notation "Q" => sectionAction (J := I) β
local notation "M₀" => EquivariantHilbertModule.haarCanonicalRectangularModule P.E μ
local notation "N₀" => EquivariantHilbertModule.haarCanonicalRectangularModule c.E μ
attribute [local instance] reducedFiberSourceCStar reducedFiberTargetCStar

local notation "J" => EquivariantHilbertModule.haarCanonicalRectangularVector P.E μ
local notation "eval" => universalReducedHaarMap μ (sectionEvaluationStarHom (𝕜 := ℂ) (B := B) t)
  (sectionEvaluationStarHom_equivariant β t)

set_option backward.isDefEq.respectTransparency false

local notation "Ψ" => haarReducedFiberEvaluation (P := P) (c := c) e μ

theorem haarReducedFiberEvaluation_intertwines_of_L1 :
    TransfersIntertwiners (X := (M₀).V) (Y := (N₀).V) (Ψ) (J) (c.E.haarCanonicalRectangularVector μ)
      (e.haarL1Map μ) :=
  transfersIntertwiners_of_denseRange _ _ _ _
    (EquivariantHilbertModule.denseRange_haarCanonicalRectangularVector P.E μ)
    (e.haarReducedFiberEvaluation_apply μ)

end Bost.Analytic.KasparovFiberEvaluation
