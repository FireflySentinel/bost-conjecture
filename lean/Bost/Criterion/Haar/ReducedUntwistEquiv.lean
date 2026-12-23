module

public import Bost.Criterion.Haar.ReducedUntwistOperator
public import Bost.LocallyCompact.HaarUntwistingK
public import Bost.LocallyCompact.UniversalReducedCrossedProduct

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace

namespace Bost.Criterion.Haar

open Analytic LocallyCompact

variable {G B H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
  {α β : IsometricAction ℂ G B} [α.StronglyContinuous] [β.StronglyContinuous] [α.PreservesStar] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (U : CoefficientUntwisting α β) (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))
  (T : G →* (H →L[ℂ] H)) (hT : ∀ g x, ‖T g x‖ = ‖x‖)
  (hc : ∀ x, Continuous fun g => T g x)
  (hCoeff : ∀ g t a, T t * ρ (α t⁻¹ a) =
    ρ (β t⁻¹ (U.transform g a)) * T (g⁻¹*t))


local notation "W" => unitaryFieldIso μ T hT hc
local notation "R₀" => reducedHaarStarSubalgebra α μ ρ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le ρ) (map_star ρ)
local notation "S₀" => reducedHaarStarSubalgebra β μ ρ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le ρ) (map_star ρ)

local instance reducedUntwistSourceCStar : NonUnitalCStarAlgebra ↥R₀ :=
  closedSubalgebraCStar R₀ isClosed_closure
local instance reducedUntwistTargetCStar : NonUnitalCStarAlgebra ↥S₀ :=
  closedSubalgebraCStar S₀ isClosed_closure

local instance reducedUntwistSourceRing : NonUnitalNormedRing ↥R₀ :=
  (reducedUntwistSourceCStar (α := α) (μ := μ) (ρ := ρ)).toNonUnitalNormedRing

local instance reducedUntwistTargetRing : NonUnitalNormedRing ↥S₀ :=
  (reducedUntwistTargetCStar (β := β) (μ := μ) (ρ := ρ)).toNonUnitalNormedRing

local instance reducedUntwistSourceAdd : NormedAddCommGroup ↥R₀ :=
  (reducedUntwistSourceRing (α := α) (μ := μ) (ρ := ρ)).toNormedAddCommGroup

local instance reducedUntwistTargetAdd : NormedAddCommGroup ↥S₀ :=
  (reducedUntwistTargetRing (β := β) (μ := μ) (ρ := ρ)).toNormedAddCommGroup

local instance reducedUntwistSourceAddCommMonoid : AddCommMonoid ↥R₀ :=
  (reducedUntwistSourceAdd (α := α) (μ := μ) (ρ := ρ)).toAddCommGroup.toAddCommMonoid

local instance reducedUntwistTargetAddCommMonoid : AddCommMonoid ↥S₀ :=
  (reducedUntwistTargetAdd (β := β) (μ := μ) (ρ := ρ)).toAddCommGroup.toAddCommMonoid

local instance reducedUntwistSourceAddMonoid : AddMonoid ↥R₀ :=
  (reducedUntwistSourceAddCommMonoid (α := α) (μ := μ) (ρ := ρ)).toAddMonoid

local instance reducedUntwistTargetAddMonoid : AddMonoid ↥S₀ :=
  (reducedUntwistTargetAddCommMonoid (β := β) (μ := μ) (ρ := ρ)).toAddMonoid

local instance reducedUntwistSourceSpace : NormedSpace ℂ ↥R₀ :=
  (reducedUntwistSourceCStar (α := α) (μ := μ) (ρ := ρ)).toNormedSpace

local instance reducedUntwistTargetSpace : NormedSpace ℂ ↥S₀ :=
  (reducedUntwistTargetCStar (β := β) (μ := μ) (ρ := ρ)).toNormedSpace

def untwistedDenseStar : HaarCrossedProduct α μ →⋆ₙₐ[ℂ] ↥S₀ := by
  let l : HaarCrossedProduct α μ →ₙₐ[ℂ] HaarCrossedProduct β μ := U.onHaarHom μ
  let r : HaarCrossedProduct β μ →ₙₐ[ℂ] ↥S₀ := (regularComparison β μ ρ).toNonUnitalAlgHom
  refine ⟨r.comp l, fun a => ?_⟩
  apply Subtype.ext
  change (regularComparisonLinear β μ ρ (U.onHaar μ (star a))).val =
    star (regularComparisonLinear β μ ρ (U.onHaar μ a)).val
  rw [← reducedUntwist_conjugacy μ U ρ T hT hc hCoeff (star a),
    ← reducedUntwist_conjugacy μ U ρ T hT hc hCoeff a]
  have hs : (regularComparisonLinear α μ ρ (star a)).val =
      star (regularComparisonLinear α μ ρ a).val :=
    congrArg Subtype.val (map_star (regularComparison α μ ρ) a)
  rw [hs,map_star]

omit [PartialOrder B] [StarOrderedRing B] in
theorem untwistedDenseStar_norm (a : HaarCrossedProduct α μ) :
    ‖untwistedDenseStar μ U ρ T hT hc hCoeff a‖ = ‖regularComparison α μ ρ a‖ := by
  change ‖(regularComparisonLinear β μ ρ (U.onHaar μ a)).val‖ = ‖(regularComparisonLinear α μ ρ a).val‖
  rw [← reducedUntwist_conjugacy μ U ρ T hT hc hCoeff a]
  exact StarAlgEquiv.norm_map _ _

omit [PartialOrder B] [StarOrderedRing B] in
theorem untwistedDenseStar_dense : DenseRange (untwistedDenseStar μ U ρ T hT hc hCoeff) := by
  intro x
  apply closure_mono _ (denseRegularComparison β μ ρ x)
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,rfl⟩ := (U.onHaarEquiv μ).surjective a
  exact ⟨b,rfl⟩

def concreteReducedUntwisting : IsometricStarAlgebraEquiv ℂ ↥R₀ ↥S₀ :=
  completeDenseStarEquiv (regularComparison α μ ρ) (untwistedDenseStar μ U ρ T hT hc hCoeff)
    (denseRegularComparison α μ ρ) (untwistedDenseStar_dense μ U ρ T hT hc hCoeff)
    (untwistedDenseStar_norm μ U ρ T hT hc hCoeff)

omit [PartialOrder B] [StarOrderedRing B] in
theorem concreteReducedUntwisting_apply (a : HaarCrossedProduct α μ) :
    (concreteReducedUntwisting μ U ρ T hT hc hCoeff).toLinearIsometryEquiv (regularComparison α μ ρ a) =
      regularComparison β μ ρ (U.onHaar μ a) := by
  exact extendDenseStarHom_apply _ _ (denseRegularComparison α μ ρ)
    (fun a => (untwistedDenseStar_norm μ U ρ T hT hc hCoeff a).le) a

def universalReducedUntwisting (hρ : Function.Injective ρ) :
    IsometricStarAlgebraEquiv ℂ ↥(UniversalReducedHaarCrossedProduct α μ)
      ↥(UniversalReducedHaarCrossedProduct β μ) := by
  let R := UniversalReducedHaarCrossedProduct α μ
  let S := UniversalReducedHaarCrossedProduct β μ
  let : NonUnitalCStarAlgebra ↥R := universalReducedHaarCStarAlgebra α μ
  let : NonUnitalCStarAlgebra ↥S := universalReducedHaarCStarAlgebra β μ
  let e₁ := haarReducedRegularEquiv α μ (faithfulCoefficientRepresentation B) ρ
    (faithfulCoefficientRepresentation_injective B) hρ
  let e₂ := concreteReducedUntwisting μ U ρ T hT hc hCoeff
  let e₃ := haarReducedRegularEquiv β μ ρ (faithfulCoefficientRepresentation B) hρ
    (faithfulCoefficientRepresentation_injective B)
  let e := e₁.toLinearIsometryEquiv.trans (e₂.toLinearIsometryEquiv.trans e₃.toLinearIsometryEquiv)
  refine ⟨e,?_,?_⟩
  · intro b c
    simp only [e,LinearIsometryEquiv.trans_apply,e₁.map_mul,e₂.map_mul,e₃.map_mul]
  · intro b
    simp only [e,LinearIsometryEquiv.trans_apply,e₁.map_star,e₂.map_star,e₃.map_star]

theorem universalReducedUntwisting_apply (hρ : Function.Injective ρ) (a : HaarCrossedProduct α μ) :
    (universalReducedUntwisting μ U ρ T hT hc hCoeff hρ).toLinearIsometryEquiv
      (universalRegularHaarComparison α μ a) = universalRegularHaarComparison β μ (U.onHaar μ a) := by
  change (haarReducedRegularEquiv β μ ρ (faithfulCoefficientRepresentation B) hρ
    (faithfulCoefficientRepresentation_injective B)).toLinearIsometryEquiv
    ((concreteReducedUntwisting μ U ρ T hT hc hCoeff).toLinearIsometryEquiv
      ((haarReducedRegularEquiv α μ (faithfulCoefficientRepresentation B) ρ
        (faithfulCoefficientRepresentation_injective B) hρ).toLinearIsometryEquiv
        (regularComparisonLinear α μ (faithfulCoefficientRepresentation B) a))) = _
  rw [haarReducedRegularEquiv_apply]
  have h := concreteReducedUntwisting_apply μ U ρ T hT hc hCoeff a
  change (concreteReducedUntwisting μ U ρ T hT hc hCoeff).toLinearIsometryEquiv
      (regularComparisonLinear α μ ρ a) = regularComparisonLinear β μ ρ (U.onHaar μ a) at h
  rw [h]
  exact haarReducedRegularEquiv_apply β μ ρ (faithfulCoefficientRepresentation B) hρ
    (faithfulCoefficientRepresentation_injective B) (U.onHaar μ a)

theorem universalReducedUntwisting_symm_apply (hρ : Function.Injective ρ) (a : HaarCrossedProduct β μ) :
    (universalReducedUntwisting μ U ρ T hT hc hCoeff hρ).toLinearIsometryEquiv.symm
      (universalRegularHaarComparison β μ a) = universalRegularHaarComparison α μ (U.symm.onHaar μ a) := by
  apply (universalReducedUntwisting μ U ρ T hT hc hCoeff hρ).toLinearIsometryEquiv.injective
  rw [LinearIsometryEquiv.apply_symm_apply,universalReducedUntwisting_apply]
  exact congrArg (universalRegularHaarComparison β μ) ((U.onHaarEquiv μ).apply_symm_apply a).symm

end Bost.Criterion.Haar
