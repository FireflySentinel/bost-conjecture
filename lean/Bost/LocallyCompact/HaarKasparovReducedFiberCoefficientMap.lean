module

public import Bost.LocallyCompact.HaarKasparovReducedFiberPairing

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped unitInterval

namespace Bost.Analytic

structure IsDenseCoefficientMap {B C : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    {M : HilbertModule ℂ B} {N : HilbertModule ℂ C} (F : M.V →L[ℂ] N.V) (q : B →⋆ₙₐ[ℂ] C) : Prop where
  dense : DenseRange F
  inner : ∀ x y, N.inner (F x) (F y) = q (M.inner x y)

def IsRightSemilinear {B C : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    {M : HilbertModule ℂ B} {N : HilbertModule ℂ C} (F : M.V →L[ℂ] N.V) (q : B →⋆ₙₐ[ℂ] C) : Prop :=
  ∀ (x : M.V) (b : B), F (M.right b x) = N.right (q b) (F x)

theorem IsDenseCoefficientMap.right {B C : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    {M : HilbertModule ℂ B} {N : HilbertModule ℂ C} {F : M.V →L[ℂ] N.V} {q : B →⋆ₙₐ[ℂ] C}
    (h : IsDenseCoefficientMap F q) : IsRightSemilinear F q :=
  fun x b => HilbertModule.rightLinear_of_dense_inner F h.dense (map_mul q) h.inner x b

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

theorem haarReducedFiber_coefficientMap :
    IsDenseCoefficientMap (M := (M₀)) (N := (N₀)) (Ψ) (eval) :=
  ⟨e.denseRange_haarReducedFiberEvaluation μ, e.haarReducedFiberEvaluation_inner μ⟩

end Bost.Analytic.KasparovFiberEvaluation
