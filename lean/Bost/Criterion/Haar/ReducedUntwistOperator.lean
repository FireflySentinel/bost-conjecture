module

public import Bost.Criterion.Haar.ReducedUnitaryField
public import Bost.LocallyCompact.HaarReducedRegularComparisonFormula
public import Bost.LocallyCompact.HaarUntwisting

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap TopologicalSpace
open scoped ENNReal InnerProductSpace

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


local notation "V" => HaarL2 (H := H) μ
local notation "W" => unitaryFieldIso μ T hT hc
local notation "R" => haarRegularCovariant α μ ρ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le ρ)
local notation "S" => haarRegularCovariant β μ ρ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le ρ)

omit [T2Space G] [LocallyCompactSpace G] in
include hCoeff in
omit [PartialOrder B] [StarOrderedRing B] [IsScalarTower ℝ ℂ H] [α.PreservesStar] [β.PreservesStar] [μ.InnerRegular] [SFinite μ] in
theorem reducedUntwist_homogeneous (g : G) (a : B) (v : V) :
    W ((R).homogeneous g a v) = (S).homogeneous g (U.transform g a) (W v) := by
  apply Lp.ext
  let z := haarRegularShift (𝕜 := ℂ) μ g v
  let z' := haarRegularShift (𝕜 := ℂ) μ g (W v)
  filter_upwards [
    unitaryFieldIso_ae μ T hT hc (haarRegularDiagonal α μ ρ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le ρ) a z),
    haarRegularDiagonal_ae α μ ρ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le ρ) a z,
    haarRegularShift_ae (𝕜 := ℂ) μ g v,
    haarRegularDiagonal_ae β μ ρ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le ρ) (U.transform g a) z',
    haarRegularShift_ae (𝕜 := ℂ) μ g (W v),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (unitaryFieldIso_ae μ T hT hc v)]
    with t h₁ h₂ h₃ h₄ h₅ h₆
  change (W (haarRegularDiagonal α μ ρ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le ρ) a z)) t =
    (haarRegularDiagonal β μ ρ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le ρ) (U.transform g a) z') t
  rw [h₁,h₂,h₄]
  change T t (ρ (α t⁻¹ a) (haarRegularShift (𝕜 := ℂ) μ g v t)) =
    ρ (β t⁻¹ (U.transform g a)) (haarRegularShift (𝕜 := ℂ) μ g (W v) t)
  rw [h₃,h₅,h₆]
  exact DFunLike.congr_fun (hCoeff g t a) (v (g⁻¹*t))

include hCoeff in
omit [PartialOrder B] [StarOrderedRing B] [α.PreservesStar] [β.PreservesStar] [μ.InnerRegular] in
theorem reducedUntwist_integrated (a : HaarCrossedProduct α μ) (v : V) :
    W ((R).integratedHaarAlgHom μ a v) = (S).integratedHaarAlgHom μ (U.onHaar μ a) (W v) := by
  change (W).toLinearIsometry.toContinuousLinearMap
    (∫ g, (R).homogeneous g (a g) v ∂μ) =
    ∫ g, (S).homogeneous g (U.onHaar μ a g) (W v) ∂μ
  rw [← (W).toLinearIsometry.toContinuousLinearMap.integral_comp_comm
    ((R).integrable_homogeneous_apply μ a.integrable v)]
  apply integral_congr_ae
  filter_upwards [U.coe_onHaar μ a] with g hg
  change W ((R).homogeneous g (a g) v) = (S).homogeneous g (U.onHaar μ a g) (W v)
  rw [hg]
  exact reducedUntwist_homogeneous μ U ρ T hT hc hCoeff g (a g) v

include hCoeff in
omit [PartialOrder B] [StarOrderedRing B] in
theorem reducedUntwist_conjugacy (a : HaarCrossedProduct α μ) :
    (W).conjStarAlgEquiv (regularComparisonLinear α μ ρ a).val =
      (regularComparisonLinear β μ ρ (U.onHaar μ a)).val := by
  apply ContinuousLinearMap.ext
  intro v
  change W ((R).integratedHaarAlgHom μ a ((W).symm v)) = (S).integratedHaarAlgHom μ (U.onHaar μ a) v
  rw [reducedUntwist_integrated μ U ρ T hT hc hCoeff,(W).apply_symm_apply]

end Bost.Criterion.Haar
