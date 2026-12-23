module

public import Bost.LocallyCompact.HaarKasparovReducedFiberRight
public import Bost.LocallyCompact.HaarReducedPathEvalInverse

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped unitInterval

namespace Bost.Analytic

def IsRightCompatible {B C B' : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra B'] {M : HilbertModule ℂ B} {N : HilbertModule ℂ C} (F : M.V →L[ℂ] N.V)
    (e : IsometricStarAlgebraEquiv ℂ B B') (ev : B' → C) : Prop :=
  ∀ (x : M.V) (b : B'), F (M.right (e.toLinearIsometryEquiv.symm b) x) = N.right (ev b) (F x)

theorem isRightCompatible_of_semilinear {B C B' : Type*} [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra B'] {M : HilbertModule ℂ B} {N : HilbertModule ℂ C}
    {F : M.V →L[ℂ] N.V} {q : B →⋆ₙₐ[ℂ] C} (h : IsRightSemilinear F q)
    {e : IsometricStarAlgebraEquiv ℂ B B'} {ev : B' → C}
    (hq : ∀ b, q (e.toLinearIsometryEquiv.symm b) = ev b) : IsRightCompatible F e ev :=
  fun x b => (h x (e.toLinearIsometryEquiv.symm b)).trans (congrArg (fun c => N.right c (F x)) (hq b))

end Bost.Analytic

namespace Bost.Analytic.KasparovFiberEvaluation

open LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [β.PreservesStar] [β.StronglyContinuous]
    {P : KasparovCycle α (sectionAction (J := I) β)} {t : I} {c : KasparovCycle α β}
    (e : KasparovFiberEvaluation P t c)
    [P.E.StronglyContinuous] [c.E.StronglyContinuous]
    [NormedSpace ℝ P.E.hilbert.V] [IsScalarTower ℝ ℂ P.E.hilbert.V]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

attribute [local instance] reducedFiberPathOrder reducedFiberPathStarOrder
attribute [local instance] reducedFiberSourceCStar reducedFiberTargetCStar
local notation "Bᵣ" => UniversalReducedHaarCrossedProduct β μ

attribute [local irreducible] EquivariantHilbertModule.haarCanonicalRectangularModule

local instance : ContinuousStar ↥(Bᵣ) := continuousStar_universalReducedHaarCrossedProduct β μ

local notation "M₀" => EquivariantHilbertModule.haarCanonicalRectangularModule P.E μ
local notation "N₀" => EquivariantHilbertModule.haarCanonicalRectangularModule c.E μ
local notation "ε" => reducedHaarPathEquiv β μ
local notation "F" => haarReducedFiberEvaluation (P := P) (c := c) e μ
local notation "ev" => universalReducedHaarMap μ (sectionEvaluationStarHom (𝕜 := ℂ) t)
  (sectionEvaluationStarHom_equivariant β t)


theorem canonicalDescendedFiber_right :
    IsRightCompatible (M := (M₀)) (N := (N₀)) (F) (ε) (fun b : C(I, ↥(Bᵣ)) => b t) :=
  isRightCompatible_of_semilinear (e.haarReducedFiberEvaluation_right μ)
    (fun b => reducedHaarPathEquiv_symm_apply β μ b t)

theorem canonicalDescendedFiber_inner (x y : (M₀).V) :
    (N₀).inner ((F) x) ((F) y) = ((ε).toLinearIsometryEquiv ((M₀).inner x y)) t :=
  (e.haarReducedFiberEvaluation_inner μ x y).trans
    (reducedHaarPathEquiv_apply β μ ((M₀).inner x y) t).symm

end Bost.Analytic.KasparovFiberEvaluation
