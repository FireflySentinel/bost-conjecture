module

public import Bost.LocallyCompact.HaarLinkingCorners
public import Bost.LocallyCompact.HaarDescentIntegrated
public import Bost.LocallyCompact.HaarRegularGroupMultiplier

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure

namespace Bost.Analytic.KasparovCycle

open LocallyCompact CovariantRepresentation

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [β.PreservesStar] [β.StronglyContinuous]
    (c : KasparovCycle α β) [c.E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "E" => c.E
local notation "V" => c.E.hilbert.V
local notation "D" => c.E.linkingModule
local notation "Y" => c.E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "λ₀" => c.E.linkingModule.compactAction
local notation "ι" => c.E.linkingModule.compactEndomorphismsInclusion
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "ρ₀" => NonUnitalStarAlgHom.comp (ρ) (ι)
local notation "ρ₀ₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ₀)
local notation "hρ₀" => NonUnitalStarAlgHom.norm_apply_le (ρ₀)
local notation "P₀" => haarRegularCovariant λ₀ μ (ρ₀ₙ) (hρ₀)


private theorem linkingCoefficients_descentGroup (g : G) (x : Lp V 1 μ) :
    (E).haarLinkingCoefficients μ (c.covariantRepresentation.haarDescentGroup μ g x) =
      groupTranslationHaarL1 μ g ((E).haarLinkingCoefficients μ x) := by
  apply HaarCrossedProduct.ext
  have h₁ := ((E).haarLinkingCoefficients_ae μ (c.covariantRepresentation.haarDescentGroup μ g x)).trans
    ((c.covariantRepresentation.haarDescentGroup_ae μ g x).fun_comp (E).linkingCreationCompact)
  have h₂' : (fun t => (E).haarLinkingCoefficients μ x (g⁻¹*t)) =ᵐ[μ]
      (fun t => (E).linkingCreationCompact (x (g⁻¹*t))) :=
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae ((E).haarLinkingCoefficients_ae μ x)
  have h₂ := (groupTranslationHaarL1_ae μ g ((E).haarLinkingCoefficients μ x)).trans (h₂'.fun_comp ((λ₀) g))
  have h₃ : (fun t => (E).linkingCreationCompact ((E).act g (x (g⁻¹*t)))) =ᵐ[μ]
      (fun t => (λ₀) g ((E).linkingCreationCompact (x (g⁻¹*t)))) :=
    ae_of_all _ fun t => ((E).linkingCreationCompact_equivariant g (x (g⁻¹*t))).symm
  exact h₁.trans (h₃.trans h₂.symm)

theorem haarCompactLinkingRectangularVector_descentGroup (g : G) (x : Lp V 1 μ) :
    ((E).haarCompactLinkingRectangularVector μ (c.covariantRepresentation.haarDescentGroup μ g x)).val =
      (P₀).group g * ((E).haarCompactLinkingRectangularVector μ x).val := by
  rw [(E).haarCompactLinkingRectangularVector_val μ, (E).haarCompactLinkingRectangularVector_val μ,
    c.linkingCoefficients_descentGroup μ g x, regularGroupMultiplier_integrated μ (ρ₀) g]

end Bost.Analytic.KasparovCycle
