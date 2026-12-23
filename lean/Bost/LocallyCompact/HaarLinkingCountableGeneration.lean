module

public import Bost.LocallyCompact.HaarLinkingCorners
public import Bost.Analytic.HilbertModuleSeparable
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

noncomputable section
open Set Filter TopologicalSpace MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "V" => E.hilbert.V
local notation "D" => E.linkingModule
local notation "K" => E.linkingModule.CompactEndomorphismAlgebra
local notation "Y" => E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "λ₀" => E.linkingModule.compactAction
local notation "λ₁" => E.linkingModule.normContinuousEndomorphismAction
local notation "ι" => E.linkingModule.compactEndomorphismsInclusion
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "ρₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ)
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le (ρ)
local notation "P" => haarRegularCovariant λ₁ μ (ρₙ) (hρ)
local notation "ρ₀" => NonUnitalStarAlgHom.comp (ρ) (ι)
local notation "ρ₀ₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ₀)
local notation "hρ₀" => NonUnitalStarAlgHom.norm_apply_le (ρ₀)
local notation "P₀" => haarRegularCovariant λ₀ μ (ρ₀ₙ) (hρ₀)
local notation "p₀" => CovariantRepresentation.representation (P) E.linkingFirstMultiplier
local notation "q₀" => CovariantRepresentation.representation (P) E.linkingSecondMultiplier
local notation "S" => E.reducedCompactLinkingAlgebra μ
local notation "U" => restrictedRectangularCorner (p₀) (q₀) S


private theorem haarLinkingCoefficientCLM_eq (x : Lp V 1 μ) :
    (show HaarCrossedProduct λ₀ μ from E.linkingCreationCompactCLM.compLpL 1 μ x) =
      E.haarLinkingCoefficients μ x := by
  apply HaarCrossedProduct.ext
  exact (E.linkingCreationCompactCLM.coeFn_compLpL x).trans (E.haarLinkingCoefficients_ae μ x).symm

theorem haarIntegratedCreation_eq (x : Lp V 1 μ) :
    (P₀).integratedHaar μ (E.linkingCreationCompactCLM.compLpL 1 μ x) =
      (E.haarCompactLinkingRectangularVector μ x).val := by
  rw [E.haarCompactLinkingRectangularVector_val μ x]
  exact congrArg ((P₀).integratedHaar μ) (E.haarLinkingCoefficientCLM_eq μ x)

def haarCompactLinkingRectangularVectorCLM : Lp V 1 μ →L[ℂ] ↥(U) :=
  (((P₀).integratedHaar μ).comp (E.linkingCreationCompactCLM.compLpL 1 μ)).codRestrict (U)
    (fun x => (E.haarIntegratedCreation_eq μ x).symm ▸ (E.haarCompactLinkingRectangularVector μ x).property)

theorem haarCompactLinkingRectangularVectorCLM_apply (x : Lp V 1 μ) :
    (E.haarCompactLinkingRectangularVectorCLM μ).toLinearMap.toFun x = E.haarCompactLinkingRectangularVector μ x :=
  Subtype.ext (E.haarIntegratedCreation_eq μ x)

theorem continuous_haarCompactLinkingRectangularVector : Continuous (E.haarCompactLinkingRectangularVector μ) :=
  (E.haarCompactLinkingRectangularVectorCLM μ).continuous.congr (E.haarCompactLinkingRectangularVectorCLM_apply μ)

theorem separableSpace_haarCompactLinkingModule [SeparableSpace B] (hE : E.hilbert.CountablyGenerated) :
    SeparableSpace ↥(U) := by
  let : SeparableSpace V := E.hilbert.separableSpace_of_countablyGenerated hE
  let : MeasurableSpace.CountablyGenerated G := BorelSpace.countablyGenerated
  let : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let : SecondCountableTopology (Lp V 1 μ) := Lp.SecondCountableTopology
  have h : DenseRange (E.haarCompactLinkingRectangularVector μ) :=
    E.denseRange_haarCompactLinkingRectangularVector μ
  exact h.separableSpace (E.continuous_haarCompactLinkingRectangularVector μ)

theorem rectangular_countablyGenerated {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] (p q : C) (hq : IsSelfAdjoint q) (S₀ : NonUnitalStarSubalgebra ℂ C)
    (hS : IsClosed (S₀ : Set C)) (h : SeparableSpace ↥(restrictedRectangularCorner p q S₀)) :
    (restrictedRectangularHilbertModule p q hq S₀ hS).CountablyGenerated := by
  let B₀ := restrictedCoefficientCorner q hq S₀
  let : IsClosed (B₀ : Set C) := isClosed_restrictedCoefficientCorner q hq S₀ hS
  let : NonUnitalCStarAlgebra B₀ := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra B₀
  let : ContinuousFunctionalCalculus ℝ C IsSelfAdjoint := IsSelfAdjoint.instContinuousFunctionalCalculus
  let : NonnegSpectrumClass ℝ C := CStarAlgebra.instNonnegSpectrumClass
  let : StarOrderedRing B₀ := Subtype.starOrderedRing B₀
  let : SeparableSpace (restrictedRectangularHilbertModule p q hq S₀ hS).V := h
  exact (restrictedRectangularHilbertModule p q hq S₀ hS).countablyGenerated_of_separableSpace

theorem countablyGenerated_haarCompactLinkingModule [SeparableSpace B] (hE : E.hilbert.CountablyGenerated) :
    (restrictedRectangularHilbertModule (p₀) (q₀) (E.regularLinkingSecondProjection_star μ)
      S (E.isClosed_reducedCompactLinkingAlgebra μ)).CountablyGenerated :=
  rectangular_countablyGenerated (p₀) (q₀) (E.regularLinkingSecondProjection_star μ)
    S (E.isClosed_reducedCompactLinkingAlgebra μ) (E.separableSpace_haarCompactLinkingModule μ hE)

end Bost.Analytic.EquivariantHilbertModule
