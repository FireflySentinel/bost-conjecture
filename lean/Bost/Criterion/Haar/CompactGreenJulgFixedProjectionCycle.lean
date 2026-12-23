module

public import Bost.Criterion.Haar.CompactGreenJulgFixedOperators
public import Bost.Criterion.Haar.CompactGreenJulgCompressionOperators
public import Bost.KK.Uniqueness.SelfAdjoint
public import Bost.Criterion.Haar.CompactGreenJulgCompressClass

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

attribute [local instance] Bost.LocallyCompact.universalReducedHaarCStarAlgebra

open Analytic LocallyCompact MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace

section Representation

variable {H A C : Type*} [Group H] [NonUnitalNormedRing A] [StarRing A] [CStarRing A]
  [NormedSpace ℂ A] [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace ℂ C]
  [StarModule ℂ C] {α : IsometricAction ℂ H A} {β : IsometricAction ℂ H C} (d : KasparovCycle α β)

def representationProjection (p : A) : d.E.hilbert.adjointable :=
  ⟨d.representation p,d.representation (star p),d.representation_star p⟩

omit [CStarRing A] in
theorem representationProjection_square (p : A) (h : p * p = p) :
    representationProjection d p * representationProjection d p = representationProjection d p :=
  Subtype.ext ((map_mul d.representation p p).symm.trans (congrArg d.representation h))

omit [CStarRing A] in
theorem representationProjection_star (p : A) (h : star p = p) :
    star (representationProjection d p) = representationProjection d p :=
  Subtype.ext ((d.E.hilbert.isAdjoint_star (representationProjection d p)).unique
    fun x y => (d.representation_star p x y).trans
      (congrArg (fun a => d.E.hilbert.inner x (d.representation a y)) h))

end Representation

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [SeparableSpace B] {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]
  (c : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β)
  [c.E.StronglyContinuous] (hf : Continuous fun g : G => c.E.translate g c.operator)

local notation "τ" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local instance greenFixedProjectionCycleTrivialContinuous : (τ).StronglyContinuous := ⟨fun _ => continuous_const⟩
local instance greenFixedProjectionCycleTrivialStar : (τ).PreservesStar := ⟨fun _ _ => rfl⟩
local instance greenFixedProjectionCycleScalarOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder _
local instance greenFixedProjectionCycleScalarStarOrder : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing _
local instance greenFixedProjectionCycleRegular : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
local instance greenFixedProjectionCycleReal : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ ℂ c.E.hilbert.V
local instance greenFixedProjectionCycleTower : IsScalarTower ℝ ℂ c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local notation "R" => (UniversalReducedHaarCrossedProduct β μ)

local notation "E" => c.E
local notation "J" => c.E.haarCanonicalRectangularVector μ
local notation "M" => c.E.haarCanonicalRectangularModule μ
local notation "Q" => greenFixedModule μ c.E
local notation "P" => greenDescendedCutoff (G := G) μ

local notation "R₀" => UniversalReducedHaarCrossedProduct τ μ

def greenDescendedCycle : KasparovCycle (IsometricAction.trivial : IsometricAction ℂ PUnit.{1} ↥R₀)
    (IsometricAction.trivial : IsometricAction ℂ PUnit.{1} ↥R) :=
  c.haarUniversalOrdinaryKasparovCycle μ hf

end Bost.Criterion.Haar
