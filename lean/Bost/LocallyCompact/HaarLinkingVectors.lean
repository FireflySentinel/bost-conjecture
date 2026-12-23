module

public import Bost.LocallyCompact.EquivariantLinking
public import Bost.LocallyCompact.UniversalReducedCrossedProduct

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact


variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "V" => E.hilbert.V
local notation "L" => E.linkingModule.CompactEndomorphismAlgebra
local notation "λ₀" => E.linkingModule.compactAction
local notation "ρ" => faithfulCoefficientRepresentation L

local instance linkingVectorReducedNorm : Norm ↥(UniversalReducedHaarCrossedProduct λ₀ μ) :=
  (universalReducedHaarCStarAlgebra λ₀ μ).toNonUnitalNormedRing.toNormedAddCommGroup.toNorm

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous]
    [E.StronglyContinuous] in
private theorem continuous_linkingCreationCompact : Continuous (E.linkingCreationCompact : V → L) :=
  E.hilbert.linkingCreationIsometry.continuous.subtype_mk _

omit [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem integrable_linkingCreationCompact (x : Lp V 1 μ) :
    Integrable (fun g => E.linkingCreationCompact (x g)) μ := by
  have hx := L1.integrable_coeFn x
  have hm : AEStronglyMeasurable (fun g => E.linkingCreationCompact (x g)) μ :=
    E.continuous_linkingCreationCompact.comp_aestronglyMeasurable hx.aestronglyMeasurable
  exact hx.norm.mono' hm (ae_of_all μ fun g => (E.norm_linkingCreationCompact (x g)).le)

def haarLinkingCoefficients (x : Lp V 1 μ) : HaarCrossedProduct λ₀ μ :=
  HaarCrossedProduct.ofIntegrable _ (E.integrable_linkingCreationCompact μ x)

omit [TopologicalSpace
  G] [IsTopologicalGroup
  G] [SecondCountableTopology
  G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
omit [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem haarLinkingCoefficients_ae (x : Lp V 1 μ) :
    (E.haarLinkingCoefficients μ x : G → L) =ᵐ[μ] fun g => E.linkingCreationCompact (x g) :=
  HaarCrossedProduct.coe_ofIntegrable _ _

omit [T2Space G] [LocallyCompactSpace G] in
omit [μ.InnerRegular] in
theorem norm_haarLinkingCoefficients (x : Lp V 1 μ) : ‖E.haarLinkingCoefficients μ x‖ = ‖x‖ := by
  rw [HaarCrossedProduct.norm_eq (E.haarLinkingCoefficients μ x), L1.norm_eq_integral_norm x]
  exact integral_congr_ae ((E.haarLinkingCoefficients_ae μ x).mono fun g hg =>
    (congrArg (fun b : L => ‖b‖) hg).trans (E.norm_linkingCreationCompact (x g)))

def reducedHaarLinkingVector (x : Lp V 1 μ) : UniversalReducedHaarCrossedProduct λ₀ μ := by
  let f := (haarRegularCovariant λ₀ μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ))
    (NonUnitalStarAlgHom.norm_apply_le (ρ))).integratedHaarAlgHom μ
  exact ⟨f (E.haarLinkingCoefficients μ x), NonUnitalSubalgebra.le_topologicalClosure _ (f.mem_range_self _)⟩

theorem norm_reducedHaarLinkingVector_le (x : Lp V 1 μ) : ‖E.reducedHaarLinkingVector μ x‖ ≤ ‖x‖ :=
  (norm_universalRegularHaarComparison_le λ₀ μ (E.haarLinkingCoefficients μ x)).trans_eq
    (E.norm_haarLinkingCoefficients μ x)

end Bost.Analytic.EquivariantHilbertModule
