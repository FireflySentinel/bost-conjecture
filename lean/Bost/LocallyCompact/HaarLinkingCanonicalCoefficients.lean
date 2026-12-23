module

public import Bost.LocallyCompact.HaarLinkingCoefficientCorner
public import Bost.LocallyCompact.HaarReducedRegularComparisonFormula

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap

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
local notation "λ₁" => E.linkingModule.normContinuousEndomorphismAction
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "P" => haarRegularCovariant λ₁ μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ)
  (NonUnitalStarAlgHom.norm_apply_le ρ)
local notation "q" => CovariantRepresentation.representation (P) E.linkingSecondMultiplier
local notation "ρ₀" => NonUnitalStarAlgHom.comp (ρ) (EquivariantHilbertModule.compactEndomorphismsInclusion (D))
local notation "ρB" => NonUnitalStarAlgHom.comp (ρ₀) (EquivariantHilbertModule.linkingCoefficientCompact E)


def transferClosedCoefficientModel {C L : Type*} [NonUnitalCStarAlgebra C]
    [NonUnitalNormedRing L] [NormedSpace ℂ L] [StarRing L]
    {S T : NonUnitalStarSubalgebra ℂ C} (h : S = T) (e : IsometricStarAlgebraEquiv ℂ ↥S L) :
    IsometricStarAlgebraEquiv ℂ ↥T L := by
  subst T
  exact e

private theorem transferClosedCoefficientModel_apply {C L : Type*} [NonUnitalCStarAlgebra C]
    [NonUnitalNormedRing L] [NormedSpace ℂ L] [StarRing L]
    {S T : NonUnitalStarSubalgebra ℂ C} (h : S = T) (e : IsometricStarAlgebraEquiv ℂ ↥S L) (x : S) :
    (transferClosedCoefficientModel h e).toLinearIsometryEquiv ⟨x.val, h ▸ x.property⟩ =
      e.toLinearIsometryEquiv x := by
  subst T
  rfl

def haarReducedRightCoefficientEquiv :=
  transferClosedCoefficientModel (L := ↥(UniversalReducedHaarCrossedProduct β μ))
    (E.haarReducedLinkingBaseAlgebra_eq_corner μ)
    (haarReducedRegularEquiv β μ (ρB) (faithfulCoefficientRepresentation B)
      E.linkingBaseRepresentation_injective (faithfulCoefficientRepresentation_injective B))

theorem haarReducedRightCoefficientEquiv_onHaar (b : HaarCrossedProduct β μ) :
    let x : ↥(E.haarReducedLinkingBaseAlgebra μ) := regularComparisonLinear β μ (ρB) b
    (E.haarReducedRightCoefficientEquiv μ).toLinearIsometryEquiv
      ⟨x.val, E.haarReducedLinkingBaseAlgebra_eq_corner μ ▸ x.property⟩ = universalRegularHaarComparison β μ b := by
  let h := E.haarReducedLinkingBaseAlgebra_eq_corner μ
  let e := haarReducedRegularEquiv β μ (ρB) (faithfulCoefficientRepresentation B)
    E.linkingBaseRepresentation_injective (faithfulCoefficientRepresentation_injective B)
  let z := regularComparisonLinear β μ (ρB) b
  exact (transferClosedCoefficientModel_apply h e z).trans
    (haarReducedRegularEquiv_apply β μ (ρB) (faithfulCoefficientRepresentation B)
      E.linkingBaseRepresentation_injective (faithfulCoefficientRepresentation_injective B) b)

end Bost.Analytic.EquivariantHilbertModule
