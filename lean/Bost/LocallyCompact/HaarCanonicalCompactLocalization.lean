module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarCanonicalDescentFormulas
public import Bost.LocallyCompact.HaarCanonicalAdjointable
public import Bost.LocallyCompact.HaarKasparovCompactCommutator

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact EquivariantHilbertModule

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (hF : Continuous fun g : G => c.E.translate g c.operator)

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


local notation "E" => c.E
local notation "M" => haarCanonicalRectangularModule c.E μ
local notation "L" => haarCompactLinkingRectangularModule c.E μ
local notation "Y" => NormContinuousEndomorphismAlgebra c.E.linkingModule
local notation "λ₁" => normContinuousEndomorphismAction c.E.linkingModule
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "P" => regularHaarRepresentation λ₁ μ (ρ)
local notation "ρA" => NonUnitalStarAlgHom.comp (ρ) (KasparovCycle.haarLeftLinkingCoefficient c.toKasparovCycle)
local notation "d" => c.haarUniversalOrdinaryKasparovCycle μ hF

theorem haarCanonicalDescended_locallyCompact (R : (E).hilbert.adjointable)
    (hR : Continuous fun g : G => (E).translate g R)
    (hK : ∀ a : A, R.val*c.representation a ∈ (E).hilbert.compactOperators)
    (f : HaarCrossedProduct α μ) :
    ((E).haarCanonicalDescendedAdjointable μ R hR).val *
      (d).representation (universalRegularHaarComparison α μ f) ∈ (M).compactOperators := by
  let σ := faithfulCoefficientRepresentation A
  let C := haarReducedRegularComparison α μ σ (ρA) (faithfulCoefficientRepresentation_injective A)
  let b := universalRegularHaarComparison α μ f
  let T := (E).haarCanonicalDescendedAdjointable μ R hR
  obtain ⟨K,hCompact,hKApply⟩ := c.haarRegularLocalization_has_compactAction μ R hK hR f
  have hCompare : (C b).val = (P).integratedHaarAlgHom μ (c.linkingLeftHaarMap μ f) := by
    have hC := haarReducedRegularComparison_apply α μ σ (ρA) (faithfulCoefficientRepresentation_injective A) f
    have hf := regularIntegrated_mapCoefficients μ c.toKasparovCycle.haarLeftLinkingCoefficient
      c.toKasparovCycle.haarLeftLinkingCoefficient_equivariant (ρ) f
    exact (congrArg Subtype.val hC).trans hf
  have he : T.val * (d).representation b = K := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change (P).representation ((E).firstLinkingMultiplier R hR) * ((C b).val * x.val) = (K x).val
    rw [hCompare,← mul_assoc,hKApply]
  change T.val * (d).representation b ∈ ((L).changeCoefficients ((E).haarReducedRightCoefficientEquiv μ)).compactOperators
  rw [he,HilbertModule.changeCoefficients_compactOperators]
  exact hCompact

end Bost.Analytic.ContinuousKasparovCycle
