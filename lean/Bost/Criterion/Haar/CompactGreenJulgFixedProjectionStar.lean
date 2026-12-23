module

public import Bost.Criterion.Haar.CompactGreenJulgFixedProjectionDef
public import Bost.Criterion.Haar.CompactGreenJulgFixedProjectionIdentity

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
local instance greenFixedProjectionStarTrivialContinuous : (τ).StronglyContinuous := ⟨fun _ => continuous_const⟩
local instance greenFixedProjectionStarTrivialStar : (τ).PreservesStar := ⟨fun _ _ => rfl⟩
local instance greenFixedProjectionStarScalarOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder _
local instance greenFixedProjectionStarScalarStarOrder : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing _
local instance greenFixedProjectionStarRegular : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
local instance greenFixedProjectionStarReal : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ ℂ c.E.hilbert.V
local instance greenFixedProjectionStarTower : IsScalarTower ℝ ℂ c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local notation "R" => (UniversalReducedHaarCrossedProduct β μ)

local notation "E" => c.E
local notation "J" => c.E.haarCanonicalRectangularVector μ
local notation "M" => c.E.haarCanonicalRectangularModule μ
local notation "Q" => greenFixedModule μ c.E
local notation "P" => greenDescendedCutoff (G := G) μ

local notation "R₀" => UniversalReducedHaarCrossedProduct τ μ

local notation "D" => greenDescendedCycle μ c hf


theorem greenFixedProjection_star : star (greenFixedProjection μ c hf)=greenFixedProjection μ c hf :=
  representationProjection_star (D) (P) (greenDescendedCutoff_star_local μ)

end Bost.Criterion.Haar
