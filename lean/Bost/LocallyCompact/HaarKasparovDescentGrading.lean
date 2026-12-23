module

public import Bost.LocallyCompact.HaarAdjointableDescentHom
public import Bost.LocallyCompact.HaarKasparovCompactCommutator

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact CovariantRepresentation

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "E" => c.E
local notation "D" => c.E.linkingModule
local notation "X" => c.E.NormContinuousEndomorphismAlgebra
local notation "Y" => c.E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "λ₁" => c.E.linkingModule.normContinuousEndomorphismAction
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "ρₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ)
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le (ρ)
local notation "P" => haarRegularCovariant λ₁ μ (ρₙ) (hρ)
local notation "π" => c.toKasparovCycle.haarLeftLinkingCoefficient


def normContinuousGrading : X :=
  (E).mkNormContinuousEndomorphism c.grading ((E).mem_normContinuousEndomorphisms_of_fixed c.grading_equivariant)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [PartialOrder B] [StarOrderedRing B] [α.PreservesStar]
    [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous] [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] in
theorem normContinuousGrading_star : star c.normContinuousGrading = c.normContinuousGrading :=
  (E).normContinuousEndomorphism_injective c.grading_star

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [PartialOrder B] [StarOrderedRing B] [α.PreservesStar]
    [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous] [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] in
theorem normContinuousGrading_square : c.normContinuousGrading * c.normContinuousGrading = 1 :=
  (E).normContinuousEndomorphism_injective c.grading_square

omit [α.PreservesStar] [α.StronglyContinuous] [NormedSpace ℝ c.E.hilbert.V]
    [IsScalarTower ℝ ℂ c.E.hilbert.V] in
private theorem firstLinkingGrading_fixed (g : G) :
    (λ₁) g ((E).firstLinkingMultiplierHom c.normContinuousGrading) =
      (E).firstLinkingMultiplierHom c.normContinuousGrading := by
  rw [← (E).firstLinkingMultiplierHom_equivariant]
  apply congrArg (E).firstLinkingMultiplierHom
  exact (E).normContinuousEndomorphism_injective (c.grading_equivariant g)

omit [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] in
private theorem firstLinkingGrading_commutes (a : A) :
    (E).firstLinkingMultiplierHom c.normContinuousGrading * (π) a =
      (π) a * (E).firstLinkingMultiplierHom c.normContinuousGrading := by
  let T₀ := (E).mkNormContinuousEndomorphism (c.toKasparovCycle.leftAdjointableCoefficient a)
    (c.toKasparovCycle.leftAdjointableCoefficient_continuous a)
  change (E).firstLinkingMultiplierHom c.normContinuousGrading * (E).firstLinkingMultiplierHom T₀ =
    (E).firstLinkingMultiplierHom T₀ * (E).firstLinkingMultiplierHom c.normContinuousGrading
  rw [← map_mul,← map_mul]
  apply congrArg (E).firstLinkingMultiplierHom
  exact (E).normContinuousEndomorphism_injective (Subtype.ext (c.representation_even a))

omit [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] in
private theorem linkingGradingCommutator_zero (a : HaarCrossedProduct α μ) :
    diagonalCommutatorHaarL1 μ ((E).firstLinkingMultiplierHom c.normContinuousGrading)
      (c.linkingLeftHaarMap μ a) = 0 := by
  let Γ := (E).firstLinkingMultiplierHom c.normContinuousGrading
  let f := c.linkingLeftHaarMap μ a
  have hf : (f : G → Y) =ᵐ[μ] fun g => (π) (a g) :=
    HaarCrossedProduct.coe_mapCoefficients (α := α) (β := λ₁) (π).toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom (A := A) (B := Y) (π)) c.toKasparovCycle.haarLeftLinkingCoefficient_equivariant a
  apply HaarCrossedProduct.ext
  filter_upwards [diagonalCommutatorHaarL1_ae μ Γ f,hf,
    Lp.coeFn_zero Y 1 μ] with g hg hfg hzero
  change diagonalCommutatorHaarL1 μ Γ f g = (0 : Lp Y 1 μ) g
  rw [hg,hfg,hzero,Pi.zero_apply]
  change Γ * (π) (a g) - (π) (a g) * (λ₁) g Γ = 0
  rw [show (λ₁) g Γ = Γ from c.firstLinkingGrading_fixed g,
    show Γ * (π) (a g) = (π) (a g) * Γ from c.firstLinkingGrading_commutes (a g),sub_self]

theorem regularGrading_commutes_integrable (a : HaarCrossedProduct α μ) :
    (E).regularFirstMultiplierHom μ c.normContinuousGrading * (P).integratedHaarAlgHom μ (c.linkingLeftHaarMap μ a) =
      (P).integratedHaarAlgHom μ (c.linkingLeftHaarMap μ a) * (E).regularFirstMultiplierHom μ c.normContinuousGrading := by
  let Γ := (E).firstLinkingMultiplierHom c.normContinuousGrading
  let f := c.linkingLeftHaarMap μ a
  have he := diagonalCommutatorHaarL1_integrated (β := λ₁) μ (ρ) Γ f
  have hz : (P).integratedHaarAlgHom μ (diagonalCommutatorHaarL1 μ Γ f) = 0 :=
    (congrArg ((P).integratedHaarAlgHom μ) (c.linkingGradingCommutator_zero μ a)).trans (map_zero _)
  exact sub_eq_zero.mp (he.symm.trans hz)

end Bost.Analytic.ContinuousKasparovCycle
