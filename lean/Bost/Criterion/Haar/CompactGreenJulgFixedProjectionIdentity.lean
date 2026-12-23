module

public import Bost.Criterion.Haar.CompactGreenJulgFixedProjectionCycle

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

attribute [local instance] Bost.LocallyCompact.universalReducedHaarCStarAlgebra

open Analytic LocallyCompact MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace


variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [SeparableSpace B] {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]
  (c : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β)
  [c.E.StronglyContinuous] (hf : Continuous fun g : G => c.E.translate g c.operator)

local notation "τ" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local instance greenFixedProjectionIdentityTrivialContinuous : (τ).StronglyContinuous := ⟨fun _ => continuous_const⟩
local instance greenFixedProjectionIdentityTrivialStar : (τ).PreservesStar := ⟨fun _ _ => rfl⟩
local instance greenFixedProjectionIdentityScalarOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder _
local instance greenFixedProjectionIdentityScalarStarOrder : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing _
local instance greenFixedProjectionIdentityRegular : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
local instance greenFixedProjectionIdentityReal : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ ℂ c.E.hilbert.V
local instance greenFixedProjectionIdentityTower : IsScalarTower ℝ ℂ c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local notation "R" => (UniversalReducedHaarCrossedProduct β μ)

local notation "E" => c.E
local notation "J" => c.E.haarCanonicalRectangularVector μ
local notation "M" => c.E.haarCanonicalRectangularModule μ
local notation "Q" => greenFixedModule μ c.E
local notation "P" => greenDescendedCutoff (G := G) μ

local notation "R₀" => UniversalReducedHaarCrossedProduct τ μ

theorem greenDescendedCutoff_star_local : star (P) = (P) := by
  unfold greenDescendedCutoff
  rw [← map_star,greenHaarScalarCutoff_star]

end Bost.Criterion.Haar
