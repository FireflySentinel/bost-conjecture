module

public import Bost.LocallyCompact.HaarKasparovReducedFiberData
public import Bost.LocallyCompact.HaarKasparovReducedFiberDense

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

attribute [local instance] reducedFiberPathOrder reducedFiberPathStarOrder

local notation "Q" => sectionAction (J := I) β
local notation "M₀" => EquivariantHilbertModule.haarCanonicalRectangularModule P.E μ
local notation "N₀" => EquivariantHilbertModule.haarCanonicalRectangularModule c.E μ
attribute [local instance] reducedFiberSourceCStar reducedFiberTargetCStar

local notation "R₁" => UniversalReducedHaarCrossedProduct (Q) μ
local notation "R₂" => UniversalReducedHaarCrossedProduct β μ
local notation "V₁" => Lp P.E.hilbert.V 1 μ

local notation "J" => EquivariantHilbertModule.haarCanonicalRectangularVector P.E μ
local notation "J₀" => EquivariantHilbertModule.haarCanonicalRectangularVector c.E μ
local notation "eval" => universalReducedHaarMap μ (sectionEvaluationStarHom (𝕜 := ℂ) (B := B) t)
  (sectionEvaluationStarHom_equivariant β t)


local notation "Ψ" => haarReducedFiberEvaluation (P := P) (c := c) e μ

private def reducedFiberCoefficientCLM : ↥(R₁) →L[ℂ] ↥(R₂) :=
  ({ toFun := fun a => (eval) a
     map_add' := map_add (eval)
     map_smul' := map_smul (eval) } : ↥(R₁) →ₗ[ℂ] ↥(R₂)).mkContinuous 1
    (fun a => (norm_reducedFiberEvaluation_le (β := β) (t := t) μ a).trans_eq (one_mul _).symm)

private theorem inner_eq_of_dense_vectors {B C V : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {M : HilbertModule ℂ B} {N : HilbertModule ℂ C} (j : V →L[ℂ] M.V)
    (F : M.V →L[ℂ] N.V) (j₁ : V → N.V) {q : B → C} (hq : Continuous q) (hj : DenseRange j)
    (happ : ∀ x, F (j x) = j₁ x) (hpair : ∀ x y, N.inner (j₁ x) (j₁ y) = q (M.inner (j x) (j y)))
    (x y : M.V) : N.inner (F x) (F y) = q (M.inner x y) :=
  HilbertModule.inner_eq_of_dense (M := M) (N := N) j F hq hj
    (fun u v => (congrArg₂ N.inner (happ u) (happ v)).trans (hpair u v)) x y

theorem haarReducedFiberEvaluation_inner (x y : (M₀).V) :
    (N₀).inner ((Ψ) x) ((Ψ) y) =
      (eval) ((M₀).inner x y) :=
  inner_eq_of_dense_vectors (M := (M₀)) (N := (N₀)) (J) (Ψ) (fun u => (J₀) (e.haarL1Map μ u))
    (q := fun a => (eval) a)
    (reducedFiberCoefficientCLM (β := β) (t := t) μ).continuous
    (EquivariantHilbertModule.denseRange_haarCanonicalRectangularVector P.E μ)
    (e.haarReducedFiberEvaluation_apply μ) (e.haarReducedFiber_pairing μ) x y

end Bost.Analytic.KasparovFiberEvaluation
