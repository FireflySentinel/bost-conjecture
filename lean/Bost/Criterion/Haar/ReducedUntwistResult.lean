module

public import Bost.Criterion.Haar.ReducedUntwistEquiv

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact

variable {G B H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
  {α β : IsometricAction ℂ G B} [α.StronglyContinuous] [β.StronglyContinuous] [α.PreservesStar] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (U : CoefficientUntwisting α β)


local notation "Source" => (UniversalReducedHaarCrossedProduct α μ)
local notation "Target" => (UniversalReducedHaarCrossedProduct β μ)

local instance reducedUntwistResultSourceCStar : NonUnitalCStarAlgebra ↥Source :=
  universalReducedHaarCStarAlgebra α μ

local instance reducedUntwistResultTargetCStar : NonUnitalCStarAlgebra ↥Target :=
  universalReducedHaarCStarAlgebra β μ

local instance reducedUntwistResultSourceRing : NonUnitalNormedRing ↥Source :=
  (reducedUntwistResultSourceCStar (α := α) (μ := μ)).toNonUnitalNormedRing

local instance reducedUntwistResultTargetRing : NonUnitalNormedRing ↥Target :=
  (reducedUntwistResultTargetCStar (β := β) (μ := μ)).toNonUnitalNormedRing

local instance reducedUntwistResultSourceSpace : NormedSpace ℂ ↥Source :=
  (reducedUntwistResultSourceCStar (α := α) (μ := μ)).toNormedSpace

local instance reducedUntwistResultTargetSpace : NormedSpace ℂ ↥Target :=
  (reducedUntwistResultTargetCStar (β := β) (μ := μ)).toNormedSpace

structure ReducedUntwistingResult where
  equiv : IsometricStarAlgebraEquiv ℂ ↥Source ↥Target
  apply_dense (a : HaarCrossedProduct α μ) :
    equiv.toLinearIsometryEquiv (universalRegularHaarComparison α μ a) =
      universalRegularHaarComparison β μ (U.onHaar μ a)
  inv_apply_dense (a : HaarCrossedProduct β μ) :
    equiv.toLinearIsometryEquiv.symm (universalRegularHaarComparison β μ a) =
      universalRegularHaarComparison α μ (U.symm.onHaar μ a)

def universalReducedUntwistingResult (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (T : G →* (H →L[ℂ] H)) (hT : ∀ g x, ‖T g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => T g x)
    (hCoeff : ∀ g t a, T t * ρ (α t⁻¹ a) = ρ (β t⁻¹ (U.transform g a)) * T (g⁻¹*t))
    (hρ : Function.Injective ρ) : ReducedUntwistingResult μ U where
  equiv := universalReducedUntwisting μ U ρ T hT hc hCoeff hρ
  apply_dense := universalReducedUntwisting_apply μ U ρ T hT hc hCoeff hρ
  inv_apply_dense := universalReducedUntwisting_symm_apply μ U ρ T hT hc hCoeff hρ

end Bost.Criterion.Haar
