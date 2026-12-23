module

public import Bost.Analytic.NonUnitalKFunctoriality
public import Bost.LocallyCompact.HaarReducedFunctoriality
public import Bost.LocallyCompact.UniversalReducedComparisonK

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

open Analytic

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

variable [PartialOrder A] [StarOrderedRing A]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.StronglyContinuous] [β.StronglyContinuous] [α.PreservesStar] [β.PreservesStar]
    (φ : A →⋆ₙₐ[ℂ] B) (hφ : ∀ g a, φ (α g a) = β g (φ a))

local notation "L₀" => HaarCrossedProduct α μ
local notation "L₁" => HaarCrossedProduct β μ
local notation "R₀" => UniversalReducedHaarCrossedProduct α μ
local notation "R₁" => UniversalReducedHaarCrossedProduct β μ

local instance sourceReducedCStar : NonUnitalCStarAlgebra R₀ :=
  universalReducedHaarCStarAlgebra α μ

local instance targetReducedCStar : NonUnitalCStarAlgebra R₁ :=
  universalReducedHaarCStarAlgebra β μ

local instance sourceReducedRing : NonUnitalNormedRing R₀ :=
  (sourceReducedCStar (α := α) (μ := μ)).toNonUnitalNormedRing

local instance targetReducedRing : NonUnitalNormedRing R₁ :=
  (targetReducedCStar (β := β) (μ := μ)).toNonUnitalNormedRing

local instance sourceReducedSpace : NormedSpace ℂ R₀ :=
  (sourceReducedCStar (α := α) (μ := μ)).toNormedSpace

local instance targetReducedSpace : NormedSpace ℂ R₁ :=
  (targetReducedCStar (β := β) (μ := μ)).toNormedSpace

local instance sourceReducedModule : Module ℂ R₀ :=
  (sourceReducedSpace (α := α) (μ := μ)).toModule

local instance targetReducedModule : Module ℂ R₁ :=
  (targetReducedSpace (β := β) (μ := μ)).toModule

local instance sourceReducedAdd : AddCommMonoid R₀ :=
  (sourceReducedRing (α := α) (μ := μ)).toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

local instance targetReducedAdd : AddCommMonoid R₁ :=
  (targetReducedRing (β := β) (μ := μ)).toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

local instance sourceReducedSemiring : NonUnitalNonAssocSemiring R₀ :=
  (sourceReducedRing (α := α) (μ := μ)).toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local instance targetReducedSemiring : NonUnitalNonAssocSemiring R₁ :=
  (targetReducedRing (β := β) (μ := μ)).toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local notation "F" => HaarCrossedProduct.mapCoefficients (μ := μ) (α := α) (β := β)
  (NonUnitalStarAlgHom.toNonUnitalAlgHom φ) (continuous_nonUnitalCStarHom φ) hφ

def haarReducedCoefficientHom : R₀ →ₙₐ[ℂ] R₁ :=
  (universalReducedHaarMap μ φ hφ).toNonUnitalAlgHom

def reducedComparisonSource : L₀ →ₙₐ[ℂ] R₀ :=
  (universalRegularHaarComparison α μ).toNonUnitalAlgHom

def reducedComparisonTarget : L₁ →ₙₐ[ℂ] R₁ :=
  (universalRegularHaarComparison β μ).toNonUnitalAlgHom

local notation "Fᵣ" => haarReducedCoefficientHom μ φ hφ
local notation "comparisonSource" => reducedComparisonSource (α := α) μ
local notation "comparisonTarget" => reducedComparisonTarget (β := β) μ

def haarIntegrableKMap (j : ℤ) :=
  let f : (L₀) →ₙₐ[ℂ] (L₁) := (F)
  have hf : Continuous f := HaarCrossedProduct.continuous_mapCoefficients (μ := μ) (α := α) (β := β)
    φ.toNonUnitalAlgHom (continuous_nonUnitalCStarHom φ) hφ
  nonUnitalKComparisonMap (𝕜 := ℂ) (E := (L₀)) (R := (L₁)) f hf j

def haarReducedKMap (j : ℤ) :=
  nonUnitalKComparisonMap (E := R₀) (R := R₁) Fᵣ
    (continuous_universalReducedHaarMap μ φ hφ) j

omit [BottData ℂ] [NeZero (BottData.d ℂ)] in
theorem coefficientComparison_square :
    NonUnitalAlgHom.comp Fᵣ comparisonSource = NonUnitalAlgHom.comp comparisonTarget F := by
  apply NonUnitalAlgHom.ext
  intro a
  exact universalReducedHaarMap_apply μ φ hφ a

end Bost.LocallyCompact
