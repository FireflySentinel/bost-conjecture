module

public import Bost.LocallyCompact.HaarLinkingCorners
public import Bost.LocallyCompact.HaarRegularIdeal

@[expose] public section

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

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
local notation "p₀" => CovariantRepresentation.representation (P) E.linkingFirstMultiplier
local notation "q₀" => CovariantRepresentation.representation (P) E.linkingSecondMultiplier
local notation "S" => E.reducedCompactLinkingAlgebra μ
local notation "L" => UniversalReducedHaarCrossedProduct λ₁ μ
local notation "H₀" => HaarL2 (H := faithfulCoefficientHilbert Y) μ


omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] in
private theorem linkingIdeal_mul (T : Y) (a : K) : ∃ b : K, (ι) b = T * (ι) a := by
  refine ⟨(D).mkCompactEndomorphism ((D).normContinuousEndomorphism T * (D).compactEndomorphism a)
    ((D).hilbert.adjointable_mul_mem_compact ((D).normContinuousEndomorphism T) ((D).compactEndomorphism_mem a)), ?_⟩
  exact (D).normContinuousEndomorphism_injective rfl

theorem reducedCompactLinking_mul_mem {x y : H₀ →L[ℂ] H₀} (hx : x ∈ L) (hy : y ∈ S) :
    x*y ∈ S :=
  regularHaarIdeal_mul_mem μ (ι) (D).compactEndomorphismsInclusion_equivariant
    (AddMonoidHomClass.isometry_of_norm (ι) (D).norm_compactEndomorphismsInclusion)
    E.linkingIdeal_mul (ρ) hx hy

abbrev haarAdjointableLinkingUpperCorner :=
  restrictedCoefficientCorner (p₀) (E.regularLinkingFirstProjection_star μ) L

def haarUpperInclusion :=
  NonUnitalStarSubalgebraClass.subtype (E.haarAdjointableLinkingUpperCorner μ)

def haarReducedLinkingRepresentation :=
  leftMultiplierRepresentation (p₀) (q₀) (E.regularLinkingSecondProjection_star μ) S
    (E.isClosed_reducedCompactLinkingAlgebra μ) (E.haarUpperInclusion μ)
    (fun a => a.property.2.1) (fun a _ hx => E.reducedCompactLinking_mul_mem μ a.property.1 hx)

end Bost.Analytic.EquivariantHilbertModule
