module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarCanonicalDescentFormulas
public import Bost.LocallyCompact.HaarCanonicalDescendedRepresentation
public import Bost.LocallyCompact.HaarKasparovFiberOperator
public import Bost.LocallyCompact.HaarKasparovReducedFiber
public import Bost.LocallyCompact.HaarDescendedPathCycle

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped unitInterval Bost.LocallyCompact

namespace Bost.Analytic

def IntertwinesRepresentationsAt {A B C : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] {M : HilbertModule ℂ B} {N : HilbertModule ℂ C}
    (F : M.V →L[ℂ] N.V) (π : A →ₙₐ[ℂ] (M.V →L[ℂ] M.V)) (π' : A →ₙₐ[ℂ] (N.V →L[ℂ] N.V)) (a : A) : Prop :=
  ∀ x : M.V, F (π a x) = π' a (F x)

theorem intertwinesRepresentationsAt_of_transfer {A B C S W : Type*} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] {M : HilbertModule ℂ B}
    {N : HilbertModule ℂ C} {F : M.V →L[ℂ] N.V} {j : S → M.V} {k : W → N.V} {φ : S → W}
    (π : A →ₙₐ[ℂ] (M.V →L[ℂ] M.V))
    (π' : A →ₙₐ[ℂ] (N.V →L[ℂ] N.V)) (a : A) (s : S → S) (t : W → W)
    (hs : ∀ y, π a (j y) = j (s y)) (htv : ∀ y, π' a (k y) = k (t y)) (h : ∀ y, φ (s y) = t (φ y))
    (ht : TransfersIntertwiners F j k φ) : IntertwinesRepresentationsAt F π π' a :=
  ht (π a) (π' a) s t hs htv h

theorem intertwinesRepresentationsAt_of_dense {A L B C : Type*} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] {M : HilbertModule ℂ B}
    {N : HilbertModule ℂ C} {F : M.V →L[ℂ] N.V} {κ : L → A}
    {π : A →ₙₐ[ℂ] (M.V →L[ℂ] M.V)} {π' : A →ₙₐ[ℂ] (N.V →L[ℂ] N.V)}
    (h : ∀ f, IntertwinesRepresentationsAt F π π' (κ f)) (hκ : DenseRange κ) (hπ : ∀ a, ‖π a‖ ≤ ‖a‖)
    (hπ' : ∀ a, ‖π' a‖ ≤ ‖a‖) (a : A) : IntertwinesRepresentationsAt F π π' a := by
  intro x
  have h₁ : Continuous π := AddMonoidHomClass.continuous_of_bound π 1 (fun y =>
    (hπ y).trans_eq (one_mul _).symm)
  have h₂ : Continuous π' := AddMonoidHomClass.continuous_of_bound π' 1 (fun y =>
    (hπ' y).trans_eq (one_mul _).symm)
  have hClosed : IsClosed {a : A | F (π a x) = π' a (F x)} :=
    isClosed_eq (F.continuous.comp (h₁.clm_apply continuous_const)) (h₂.clm_apply continuous_const)
  refine closure_minimal ?_ hClosed (hκ a)
  rintro _ ⟨f,rfl⟩
  exact h f x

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

local notation "Aᵣ" => UniversalReducedHaarCrossedProduct α μ
local notation "D" => P.haarUniversalOrdinaryKasparovCycle μ hP
local notation "D₀" => c.haarUniversalOrdinaryKasparovCycle μ hc
local notation "M₀" => EquivariantHilbertModule.haarCanonicalRectangularModule P.E μ
local notation "N₀" => EquivariantHilbertModule.haarCanonicalRectangularModule c.E μ
local notation "F" => e.haarReducedFiberEvaluation μ

attribute [local irreducible] EquivariantHilbertModule.haarCanonicalRectangularModule

set_option backward.isDefEq.respectTransparency false

theorem canonicalDescendedFiber_representation_dense (f : HaarCrossedProduct α μ) :
    IntertwinesRepresentationsAt (M := (M₀)) (N := (N₀)) (F) (P.haarCanonicalDescendedRepresentation μ hP)
      (c.haarCanonicalDescendedRepresentation μ hc) (universalRegularHaarComparison α μ f) :=
  intertwinesRepresentationsAt_of_transfer _ _ _
    (P.haarL1Left μ f) (c.haarL1Left μ f)
    (P.haarCanonicalDescendedRepresentation_haar μ hP f)
    (c.haarCanonicalDescendedRepresentation_haar μ hc f)
    (e.haarL1Map_left μ f) (e.haarReducedFiberEvaluation_intertwines_of_L1 μ)

end Bost.Analytic.KasparovFiberEvaluation
