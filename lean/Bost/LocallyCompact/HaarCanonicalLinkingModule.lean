module

public import Bost.LocallyCompact.HaarLinkingCanonicalCoefficients
public import Bost.LocallyCompact.HaarLinkingCountableGeneration

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "D" => E.linkingModule
local notation "Y" => E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "Bᵣ" => UniversalReducedHaarCrossedProduct β μ
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "ρ₀" => NonUnitalStarAlgHom.comp (ρ) (EquivariantHilbertModule.compactEndomorphismsInclusion (D))
local notation "ρB" => NonUnitalStarAlgHom.comp (ρ₀) (EquivariantHilbertModule.linkingCoefficientCompact E)

local notation "λ₁" => E.linkingModule.normContinuousEndomorphismAction
local notation "P" => haarRegularCovariant λ₁ μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ))
  (NonUnitalStarAlgHom.norm_apply_le (ρ))
local notation "q" => CovariantRepresentation.representation (P) E.linkingSecondMultiplier
local notation "Pᵦ" => haarRegularCovariant β μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρB))
  (NonUnitalStarAlgHom.norm_apply_le (ρB))
local notation "B₀" => restrictedCoefficientCorner (q) (E.regularLinkingSecondProjection_star μ)
  (E.reducedCompactLinkingAlgebra μ)


def changeModuleCoefficients {C D₀ : Type*} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D₀]
    (S : NonUnitalStarSubalgebra ℂ C) (T : NonUnitalStarSubalgebra ℂ D₀)
    (hS : IsClosed (S : Set C)) (hT : IsClosed (T : Set D₀))
    (M : HilbertModule ℂ ↥S) (e : IsometricStarAlgebraEquiv ℂ ↥S ↥T) : HilbertModule ℂ ↥T :=
  letI : IsClosed (S : Set C) := hS
  letI : IsClosed (T : Set D₀) := hT
  letI : NonUnitalCStarAlgebra ↥S := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra S
  letI : NonUnitalCStarAlgebra ↥T := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra T
  M.changeCoefficients e

theorem changeModuleCoefficients_inner {C D₀ : Type*} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D₀]
    (S : NonUnitalStarSubalgebra ℂ C) (T : NonUnitalStarSubalgebra ℂ D₀)
    (hS : IsClosed (S : Set C)) (hT : IsClosed (T : Set D₀))
    (M : HilbertModule ℂ ↥S) (e : IsometricStarAlgebraEquiv ℂ ↥S ↥T) (x y : M.V) :
    (changeModuleCoefficients S T hS hT M e).inner x y = e.toLinearIsometryEquiv (M.inner x y) := rfl

theorem changeModuleCoefficients_right {C D₀ : Type*} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D₀]
    (S : NonUnitalStarSubalgebra ℂ C) (T : NonUnitalStarSubalgebra ℂ D₀)
    (hS : IsClosed (S : Set C)) (hT : IsClosed (T : Set D₀))
    (M : HilbertModule ℂ ↥S) (e : IsometricStarAlgebraEquiv ℂ ↥S ↥T) (a : ↥T) (x : M.V) :
    (changeModuleCoefficients S T hS hT M e).right a x = M.right (e.toLinearIsometryEquiv.symm a) x := rfl

def changeModuleCoefficientsAdjointable {C D₀ : Type*} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D₀]
    (S : NonUnitalStarSubalgebra ℂ C) (T : NonUnitalStarSubalgebra ℂ D₀)
    (hS : IsClosed (S : Set C)) (hT : IsClosed (T : Set D₀))
    (M : HilbertModule ℂ ↥S) (e : IsometricStarAlgebraEquiv ℂ ↥S ↥T) (U : M.adjointable) :
    (changeModuleCoefficients S T hS hT M e).adjointable :=
  ⟨U.val, (star U).val, fun x y => congrArg e.toLinearIsometryEquiv (M.isAdjoint_star U x y)⟩

theorem changeModuleCoefficientsAdjointable_star_val {C D₀ : Type*} [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra D₀] (S : NonUnitalStarSubalgebra ℂ C) (T : NonUnitalStarSubalgebra ℂ D₀)
    (hS : IsClosed (S : Set C)) (hT : IsClosed (T : Set D₀))
    (M : HilbertModule ℂ ↥S) (e : IsometricStarAlgebraEquiv ℂ ↥S ↥T) (U : M.adjointable) :
    (star (changeModuleCoefficientsAdjointable S T hS hT M e U)).val = (star U).val :=
  ((changeModuleCoefficients S T hS hT M e).isAdjoint_star _).unique
    (fun x y => congrArg e.toLinearIsometryEquiv (M.isAdjoint_star U x y))

def haarCanonicalRectangularModule :=
  changeModuleCoefficients _ (Bᵣ) (isClosed_restrictedCoefficientCorner _ _ _
    (E.isClosed_reducedCompactLinkingAlgebra μ)) isClosed_closure
    (E.haarCompactLinkingRectangularModule μ) (E.haarReducedRightCoefficientEquiv μ)

variable [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V]

def haarCanonicalRectangularVector : Lp E.hilbert.V 1 μ →L[ℂ] (E.haarCanonicalRectangularModule μ).V :=
  E.haarCompactLinkingRectangularVectorCLM μ

omit [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V] in
theorem denseRange_haarCanonicalRectangularVector : DenseRange (E.haarCanonicalRectangularVector μ) := by
  have h : ⇑(E.haarCanonicalRectangularVector μ) = E.haarCompactLinkingRectangularVector μ :=
    funext (E.haarCompactLinkingRectangularVectorCLM_apply μ)
  rw [h]
  exact E.denseRange_haarCompactLinkingRectangularVector μ

theorem haarCanonicalRectangularVector_inner (x y : Lp E.hilbert.V 1 μ) :
    (E.haarCanonicalRectangularModule μ).inner (E.haarCanonicalRectangularVector μ x)
      (E.haarCanonicalRectangularVector μ y) = universalRegularHaarComparison β μ (E.haarL1Pairing μ x y) := by
  let M := E.haarCompactLinkingRectangularModule μ
  let u := E.haarCompactLinkingRectangularVector μ x
  let v := E.haarCompactLinkingRectangularVector μ y
  let b := E.haarL1Pairing μ x y
  let z : ↥(E.haarReducedLinkingBaseAlgebra μ) := regularComparisonLinear β μ (ρB) b
  refine (changeModuleCoefficients_inner _ _ _ _ _ _ _ _).trans ?_
  let e := (E.haarReducedRightCoefficientEquiv μ).toLinearIsometryEquiv
  have hPair : M.inner u v = ⟨z.val, E.haarReducedLinkingBaseAlgebra_eq_corner μ ▸ z.property⟩ :=
    Subtype.ext (E.haarCompactLinkingRectangularVector_pairing μ x y)
  have hVector := congrArg₂ M.inner
    (E.haarCompactLinkingRectangularVectorCLM_apply μ x) (E.haarCompactLinkingRectangularVectorCLM_apply μ y)
  exact (congrArg e (hVector.trans hPair)).trans (E.haarReducedRightCoefficientEquiv_onHaar μ b)

omit [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V] in
theorem haarCanonicalRectangularVector_apply (x : Lp E.hilbert.V 1 μ) :
    E.haarCanonicalRectangularVector μ x = E.haarCompactLinkingRectangularVector μ x :=
  E.haarCompactLinkingRectangularVectorCLM_apply μ x

private theorem changeRectangularCoefficients_right {D₀ D₁ : Type*} [CStarAlgebra D₀] [PartialOrder D₀]
    [StarOrderedRing D₀] [NonUnitalCStarAlgebra D₁] (p q₀ : D₀) (hq : IsSelfAdjoint q₀)
    (S : NonUnitalStarSubalgebra ℂ D₀) (hS : IsClosed (S : Set D₀)) (T : NonUnitalStarSubalgebra ℂ D₁)
    (hB : IsClosed (restrictedCoefficientCorner q₀ hq S : Set D₀)) (hT : IsClosed (T : Set D₁))
    (e : IsometricStarAlgebraEquiv ℂ ↥(restrictedCoefficientCorner q₀ hq S) ↥T) (a : ↥T)
    (b : ↥(restrictedCoefficientCorner q₀ hq S)) (hab : e.toLinearIsometryEquiv b = a)
    (x y : ↥(restrictedRectangularCorner p q₀ S)) (hxy : y.val = x.val * b.val) :
    (changeModuleCoefficients _ T hB hT (restrictedRectangularHilbertModule p q₀ hq S hS) e).right a x = y := by
  subst hab
  exact (changeModuleCoefficients_right _ _ _ _ _ _ _ _).trans
    ((congrArg (fun d => (restrictedRectangularHilbertModule p q₀ hq S hS).right d x)
      (e.toLinearIsometryEquiv.symm_apply_apply b)).trans (Subtype.ext hxy.symm))

theorem haarCanonicalRectangularVector_right (x : Lp E.hilbert.V 1 μ) (b : HaarCrossedProduct β μ) :
    (E.haarCanonicalRectangularModule μ).right (universalRegularHaarComparison β μ b)
      (E.haarCanonicalRectangularVector μ x) =
      E.haarCanonicalRectangularVector μ (E.haarL1Right μ x b) :=
  changeRectangularCoefficients_right _ _ _ _ _ _ _ _ _ _
    ⟨(regularComparisonLinear β μ (ρB) b).val,
      E.haarReducedLinkingBaseAlgebra_eq_corner μ ▸ (regularComparisonLinear β μ (ρB) b).property⟩
    (E.haarReducedRightCoefficientEquiv_onHaar μ b) _ _
    ((congrArg Subtype.val (E.haarCompactLinkingRectangularVectorCLM_apply μ (E.haarL1Right μ x b))).trans
      ((E.haarCompactLinkingRectangularVector_right μ x b).trans
        (congrArg (· * (Pᵦ).integratedHaarAlgHom μ b)
          (congrArg Subtype.val (E.haarCompactLinkingRectangularVectorCLM_apply μ x)).symm)))

end Bost.Analytic.EquivariantHilbertModule
