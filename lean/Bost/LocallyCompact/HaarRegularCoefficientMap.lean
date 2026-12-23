module

public import Bost.LocallyCompact.ReducedCrossedProduct
public import Bost.LocallyCompact.HaarFunctoriality

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set

namespace Bost.LocallyCompact

variable {G A B H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.StronglyContinuous] [β.StronglyContinuous] [α.PreservesStar] [β.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (φ : A →⋆ₙₐ[ℂ] B) (hφ : ∀ g a, φ (α g a) = β g (φ a))
    (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))

local notation "ρA" => ρ.comp φ
local notation "hA" => NonUnitalStarAlgHom.norm_apply_le (ρA)
local notation "hB" => NonUnitalStarAlgHom.norm_apply_le ρ
local notation "R" => haarRegularCovariant α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρA)) (hA)
local notation "S" => haarRegularCovariant β μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ) (hB)
local notation "V" => HaarL2 (H := H) μ


theorem continuous_nonUnitalCStarHom (ψ : A →⋆ₙₐ[ℂ] B) : Continuous ψ :=
  (({ toFun := ψ
      map_add' := map_add ψ
      map_smul' := map_smul ψ } : A →ₗ[ℂ] B).mkContinuous 1
    (fun a => (NonUnitalStarAlgHom.norm_apply_le ψ a).trans_eq (one_mul _).symm)).continuous

omit [T2Space G] [LocallyCompactSpace G] [IsScalarTower ℝ ℂ H] [α.PreservesStar] [β.PreservesStar]
    [μ.InnerRegular] [SFinite μ] in
include hφ in
theorem regularDiagonal_restrict (a : A) : (R).representation a = (S).representation (φ a) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [haarRegularDiagonal_ae α μ (ρA).toNonUnitalAlgHom (hA) a v,
    haarRegularDiagonal_ae β μ ρ.toNonUnitalAlgHom (hB) (φ a) v] with g hg hg'
  change (haarRegularDiagonal α μ (ρA).toNonUnitalAlgHom (hA) a v) g =
    (haarRegularDiagonal β μ ρ.toNonUnitalAlgHom (hB) (φ a) v) g
  rw [hg, hg']
  change ρ (φ (α g⁻¹ a)) (v g) = ρ (β g⁻¹ (φ a)) (v g)
  rw [hφ]

omit [α.PreservesStar] [β.PreservesStar] [μ.InnerRegular] in
theorem regularIntegrated_mapCoefficients (a : HaarCrossedProduct α μ) :
    (R).integratedHaarAlgHom μ a = (S).integratedHaarAlgHom μ
      (HaarCrossedProduct.mapCoefficients φ.toNonUnitalAlgHom (continuous_nonUnitalCStarHom φ) hφ a) := by
  let b := HaarCrossedProduct.mapCoefficients φ.toNonUnitalAlgHom (continuous_nonUnitalCStarHom φ) hφ a
  apply ContinuousLinearMap.ext
  intro v
  change (∫ g, (R).homogeneous g (a g) v ∂μ) = ∫ g, (S).homogeneous g (b g) v ∂μ
  apply integral_congr_ae
  filter_upwards [HaarCrossedProduct.coe_mapCoefficients φ.toNonUnitalAlgHom (continuous_nonUnitalCStarHom φ) hφ a] with g hg
  change (R).representation (a g) ((R).group g v) = (S).representation (b g) ((S).group g v)
  rw [hg, regularDiagonal_restrict μ φ hφ ρ]
  rfl

local notation "R₀" => reducedHaarStarSubalgebra α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρA)) (hA) (map_star (ρA))
local notation "S₀" => reducedHaarStarSubalgebra β μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ) (hB) (map_star ρ)

include hφ in
theorem regularClosure_restrict_subset : (R₀ : Set (V →L[ℂ] V)) ⊆ (S₀ : Set (V →L[ℂ] V)) := by
  apply closure_minimal _ isClosed_closure
  rintro T ⟨a,rfl⟩
  apply subset_closure
  exact ⟨_, (regularIntegrated_mapCoefficients μ φ hφ ρ a).symm⟩

def reducedRegularCoefficientMap : (R₀ : Type _) →⋆ₙₐ[ℂ] (S₀ : Type _) where
  toFun x := ⟨x.val, regularClosure_restrict_subset μ φ hφ ρ x.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

theorem continuous_reducedRegularCoefficientMap :
    Continuous (reducedRegularCoefficientMap μ φ hφ ρ) :=
  continuous_subtype_val.subtype_mk (fun x : ↥(R₀) =>
    regularClosure_restrict_subset μ φ hφ ρ x.property)

theorem norm_reducedRegularCoefficientMap (a : R₀) : ‖reducedRegularCoefficientMap μ φ hφ ρ a‖ = ‖a‖ := rfl

end Bost.LocallyCompact
