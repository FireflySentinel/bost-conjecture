module

public import Bost.LocallyCompact.HaarReducedRegularComparisonFormula
public import Bost.LocallyCompact.HaarRegularCoefficientMap
public import Bost.LocallyCompact.UniversalReducedCrossedProduct

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.StronglyContinuous] [β.StronglyContinuous] [α.PreservesStar] [β.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (φ : A →⋆ₙₐ[ℂ] B) (hφ : ∀ g a, φ (α g a) = β g (φ a))

local notation "ρ" => faithfulCoefficientRepresentation A
local notation "σ" => faithfulCoefficientRepresentation B
local notation "σA" => NonUnitalStarAlgHom.comp (σ) φ


local notation "R" => UniversalReducedHaarCrossedProduct α μ
local notation "S" => UniversalReducedHaarCrossedProduct β μ
local notation "T" => reducedHaarStarSubalgebra α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (σA))
  (NonUnitalStarAlgHom.norm_apply_le (σA)) (map_star (σA))

local instance sourceCStar : NonUnitalCStarAlgebra ↥(R) :=
  universalReducedHaarCStarAlgebra α μ

local instance targetCStar : NonUnitalCStarAlgebra ↥(S) :=
  universalReducedHaarCStarAlgebra β μ

local instance intermediateCStar : NonUnitalCStarAlgebra ↥(T) :=
  closedSubalgebraCStar (T) isClosed_closure

local instance sourceRing : NonUnitalNormedRing ↥(R) :=
  (sourceCStar (α := α) (μ := μ)).toNonUnitalNormedRing

local instance targetRing : NonUnitalNormedRing ↥(S) :=
  (targetCStar (β := β) (μ := μ)).toNonUnitalNormedRing

local instance intermediateRing : NonUnitalNormedRing ↥(T) :=
  (intermediateCStar (α := α) (μ := μ) (φ := φ)).toNonUnitalNormedRing

local instance sourceAdd : AddCommMonoid ↥(R) :=
  (sourceRing (α := α) (μ := μ)).toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

local instance targetAdd : AddCommMonoid ↥(S) :=
  (targetRing (β := β) (μ := μ)).toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

local instance intermediateAdd : AddCommMonoid ↥(T) :=
  (intermediateRing (α := α) (μ := μ) (φ := φ)).toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

local instance sourceSemiring : NonUnitalNonAssocSemiring ↥(R) :=
  (sourceRing (α := α) (μ := μ)).toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local instance targetSemiring : NonUnitalNonAssocSemiring ↥(S) :=
  (targetRing (β := β) (μ := μ)).toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local instance intermediateSemiring : NonUnitalNonAssocSemiring ↥(T) :=
  (intermediateRing (α := α) (μ := μ) (φ := φ)).toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local instance sourceModule : Module ℂ ↥(R) :=
  (sourceCStar (α := α) (μ := μ)).toNormedSpace.toModule

local instance targetModule : Module ℂ ↥(S) :=
  (targetCStar (β := β) (μ := μ)).toNormedSpace.toModule

local instance intermediateModule : Module ℂ ↥(T) :=
  (intermediateCStar (α := α) (μ := μ) (φ := φ)).toNormedSpace.toModule

local instance sourceAction : DistribMulAction ℂ ↥(R) :=
  (sourceModule (α := α) (μ := μ)).toDistribMulAction

local instance targetAction : DistribMulAction ℂ ↥(S) :=
  (targetModule (β := β) (μ := μ)).toDistribMulAction

local instance intermediateAction : DistribMulAction ℂ ↥(T) :=
  (intermediateModule (α := α) (μ := μ) (φ := φ)).toDistribMulAction

def universalReducedHaarMap : ↥(R) →⋆ₙₐ[ℂ] ↥(S) :=
  NonUnitalStarAlgHom.comp (A := ↥(R)) (B := ↥(T)) (C := ↥(S)) (reducedRegularCoefficientMap μ φ hφ (σ))
    (haarReducedRegularComparison α μ (ρ) (σA) (faithfulCoefficientRepresentation_injective A))

theorem continuous_universalReducedHaarMap : Continuous (universalReducedHaarMap μ φ hφ) :=
  (continuous_reducedRegularCoefficientMap μ φ hφ (σ)).comp
    (continuous_haarReducedRegularComparison α μ (ρ) (σA) (faithfulCoefficientRepresentation_injective A))

theorem universalReducedHaarMap_apply (f : HaarCrossedProduct α μ) :
    universalReducedHaarMap μ φ hφ (universalRegularHaarComparison α μ f) =
      universalRegularHaarComparison β μ
        (HaarCrossedProduct.mapCoefficients φ.toNonUnitalAlgHom (continuous_nonUnitalCStarHom φ) hφ f) := by
  change reducedRegularCoefficientMap μ φ hφ (σ)
    (haarReducedRegularComparison α μ (ρ) (σA) (faithfulCoefficientRepresentation_injective A)
      (regularComparisonLinear α μ (ρ) f)) = _
  rw [haarReducedRegularComparison_apply]
  apply Subtype.ext
  exact regularIntegrated_mapCoefficients μ φ hφ (σ) f

end Bost.LocallyCompact
