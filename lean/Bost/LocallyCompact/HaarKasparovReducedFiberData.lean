module

public import Bost.Analytic.DenseHilbertModuleEvaluation
public import Bost.LocallyCompact.HaarCanonicalLinkingModule
public import Bost.LocallyCompact.HaarKasparovFiberL1
public import Bost.LocallyCompact.HaarReducedHomotopy

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped unitInterval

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

local instance reducedFiberPathOrder : PartialOrder C(I, B) := CStarAlgebra.spectralOrder C(I, B)
local instance reducedFiberPathStarOrder : StarOrderedRing C(I, B) := CStarAlgebra.spectralOrderedRing C(I, B)

local notation "Q" => sectionAction (J := I) β
local notation "M₀" => EquivariantHilbertModule.haarCanonicalRectangularModule P.E μ
local notation "N₀" => EquivariantHilbertModule.haarCanonicalRectangularModule c.E μ
local instance reducedFiberSourceCStar : NonUnitalCStarAlgebra ↥(UniversalReducedHaarCrossedProduct (Q) μ) :=
  universalReducedHaarCStarAlgebra (Q) μ
local instance reducedFiberTargetCStar : NonUnitalCStarAlgebra ↥(UniversalReducedHaarCrossedProduct β μ) :=
  universalReducedHaarCStarAlgebra β μ

local notation "R₁" => UniversalReducedHaarCrossedProduct (Q) μ
local notation "R₂" => UniversalReducedHaarCrossedProduct β μ
local notation "V₁" => Lp P.E.hilbert.V 1 μ

local notation "J" => EquivariantHilbertModule.haarCanonicalRectangularVector P.E μ
local notation "J₀" => EquivariantHilbertModule.haarCanonicalRectangularVector c.E μ
local notation "eval" => universalReducedHaarMap μ (sectionEvaluationStarHom (𝕜 := ℂ) (B := B) t)
  (sectionEvaluationStarHom_equivariant β t)

set_option backward.isDefEq.respectTransparency false

theorem haarReducedFiber_pairing (x y : Lp P.E.hilbert.V 1 μ) :
    (N₀).inner ((J₀) (e.haarL1Map μ x)) ((J₀) (e.haarL1Map μ y)) = (eval) ((M₀).inner ((J) x) ((J) y)) := by
  let a := P.E.haarL1Pairing μ x y
  have h₁ := P.E.haarCanonicalRectangularVector_inner μ x y
  have h₂ := c.E.haarCanonicalRectangularVector_inner μ (e.haarL1Map μ x) (e.haarL1Map μ y)
  have h₃ := universalReducedHaarMap_apply μ (sectionEvaluationStarHom (𝕜 := ℂ) t)
    (sectionEvaluationStarHom_equivariant β t) a
  have h₄ := congrArg (universalRegularHaarComparison β μ) (e.haarL1Map_pairing μ x y)
  exact h₂.trans (h₄.symm.trans (h₃.symm.trans (congrArg (eval) h₁).symm))

def haarReducedFiberAtIntegrable : Lp P.E.hilbert.V 1 μ →L[ℂ] (N₀).V :=
  (J₀).comp (e.haarL1Map μ)

omit [PartialOrder B] [StarOrderedRing B] in
theorem norm_reducedFiberEvaluation_le (a : UniversalReducedHaarCrossedProduct (Q) μ) :
    ‖(eval) a‖ ≤ ‖a‖ :=
  norm_reducedHaarFamilyAt_le (α := Q) (β := β) (T := I) μ
    (sectionEvaluationStarHom (𝕜 := ℂ) (B := B)) (sectionEvaluationStarHom_equivariant β) t a

def haarReducedFiberEvaluation : (M₀).V →L[ℂ] (N₀).V :=
  HilbertModule.extendDenseEvaluation (B := ↥(R₁)) (C := ↥(R₂)) (V := (V₁))
    (M := (M₀)) (N := (N₀)) (J) (e.haarReducedFiberAtIntegrable μ)

local notation "Ψ" => haarReducedFiberEvaluation (P := P) (c := c) e μ

theorem haarReducedFiberEvaluation_apply (x : Lp P.E.hilbert.V 1 μ) :
    (Ψ) ((J) x) = (J₀) (e.haarL1Map μ x) :=
  HilbertModule.extendDenseEvaluation_apply (B := ↥(R₁)) (C := ↥(R₂)) (V := (V₁))
    (M := (M₀)) (N := (N₀)) (J) (e.haarReducedFiberAtIntegrable μ) (q := fun a => (eval) a)
    (norm_reducedFiberEvaluation_le (β := β) (t := t) μ)
    (EquivariantHilbertModule.denseRange_haarCanonicalRectangularVector P.E μ) (e.haarReducedFiber_pairing μ) x

end Bost.Analytic.KasparovFiberEvaluation
