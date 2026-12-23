module

public import Bost.LocallyCompact.HaarCanonicalLinkingModule
public import Bost.LocallyCompact.HaarLinkingDescentOperator
public import Bost.LocallyCompact.HaarDescendedVectors

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "R" => E.haarCanonicalRectangularModule μ
local notation "L" => E.haarCompactLinkingRectangularModule μ
local notation "J" => E.haarCanonicalRectangularVector μ

def haarCanonicalDescendedAdjointable (T : E.hilbert.adjointable)
    (hT : Continuous fun g : G => E.translate g T) : (R).adjointable :=
  changeModuleCoefficientsAdjointable _ _ _ _ (L) (E.haarReducedRightCoefficientEquiv μ)
    (E.haarDescendAdjointable μ T hT)

private theorem changeAdjointable_apply {D₀ D₁ X : Type*} [CStarAlgebra D₀] [PartialOrder D₀]
    [StarOrderedRing D₀] [NonUnitalCStarAlgebra D₁] (p q₀ : D₀) (hq : IsSelfAdjoint q₀)
    (S : NonUnitalStarSubalgebra ℂ D₀) (hS : IsClosed (S : Set D₀)) (T : NonUnitalStarSubalgebra ℂ D₁)
    (hB : IsClosed (restrictedCoefficientCorner q₀ hq S : Set D₀)) (hT : IsClosed (T : Set D₁))
    (e : IsometricStarAlgebraEquiv ℂ ↥(restrictedCoefficientCorner q₀ hq S) ↥T)
    (U : (restrictedRectangularHilbertModule p q₀ hq S hS).adjointable) (a : D₀)
    (v : X → ↥(restrictedRectangularCorner p q₀ S)) (g : X → X)
    (hv : ∀ y, a * (v y).val = (v (g y)).val)
    (hU : ActsByLeftMul p q₀ hq S hS U a) (x : X) :
    (changeModuleCoefficientsAdjointable _ T hB hT (restrictedRectangularHilbertModule p q₀ hq S hS) e U).val
      (v x) = v (g x) :=
  Subtype.ext ((hU _).trans (hv x))

omit [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V] in
theorem haarCanonicalDescendedAdjointable_apply_haar (T : E.hilbert.adjointable)
    (hT : Continuous fun g : G => E.translate g T) (x : Lp E.hilbert.V 1 μ) :
    (E.haarCanonicalDescendedAdjointable μ T hT).val ((J) x)=
      (J) (T.val.compLpL 1 μ x) :=
  changeAdjointable_apply _ _ _ _ _ _ _ _ _ (E.haarDescendAdjointable μ T hT) _
    (fun y => E.haarCompactLinkingRectangularVectorCLM μ y) (fun y => T.val.compLpL 1 μ y)
    (E.firstLinkingMultiplier_mul_rectangularVector μ T hT)
    (E.actsByLeftMul_haarDescendAdjointable μ T hT) x

end Bost.Analytic.EquivariantHilbertModule
