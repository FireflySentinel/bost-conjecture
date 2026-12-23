module
public import Bost.Criterion.Haar.Pointwise
public import Bost.LocallyCompact.HaarReducedRegularComparison
public import Bost.LocallyCompact.UniversalReducedCrossedProduct
@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
namespace Bost.Criterion.Haar
open Analytic LocallyCompact
variable {G A B H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
  (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B)
  [α.StronglyContinuous] [β.StronglyContinuous] [α.PreservesStar] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))
local notation "R" => regularHaarRepresentation α μ ρ
local notation "S" => regularHaarRepresentation β μ σ
local notation "V" => HaarL2 (H:=H) μ

omit [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [NormedSpace ℝ H]
    [CompleteSpace H] in
omit [IsScalarTower ℝ ℂ H] [InnerRegular μ] [SFinite μ] in
theorem constantOp_shift (T : H →L[ℂ] H) (g : G) (v : V) :
    T.compLpL 2 μ (haarRegularShift (𝕜:=ℂ) μ g v) =
      haarRegularShift (𝕜:=ℂ) μ g (T.compLpL 2 μ v) := by
  apply Lp.ext
  filter_upwards [T.coeFn_compLpL (haarRegularShift (𝕜:=ℂ) μ g v),
    haarRegularShift_ae (𝕜:=ℂ) μ g v,
    haarRegularShift_ae (𝕜:=ℂ) μ g (T.compLpL 2 μ v),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (T.coeFn_compLpL (p:=2) v)] with h h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]

variable (L : A →L[ℂ] B) (U W : H →L[ℂ] H)
  (hL : ∀ g a, σ (β g (L a)) = U * ρ (α g a) * W)

include hL in
omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
  [IsScalarTower ℝ ℂ H] [α.PreservesStar] [β.PreservesStar] [InnerRegular μ] [SFinite μ] in
omit [T2Space G] [LocallyCompactSpace G] in
theorem regular_pointwise_diagonal (a : A) (v : V) :
    (S).representation (L a) v = U.compLpL 2 μ ((R).representation a (W.compLpL 2 μ v)) := by
  apply Lp.ext
  change (haarRegularDiagonal β μ σ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le σ) (L a) v : G → H) =ᵐ[μ] _
  filter_upwards [haarRegularDiagonal_ae β μ σ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le σ) (L a) v,
    U.coeFn_compLpL ((R).representation a (W.compLpL 2 μ v)),
    haarRegularDiagonal_ae α μ ρ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le ρ) a (W.compLpL 2 μ v),
    W.coeFn_compLpL v] with g h₁ h₂ h₃ h₄
  change ((R).representation a (W.compLpL 2 μ v)) g =
    ρ (α g⁻¹ a) ((W.compLpL 2 μ v) g) at h₃
  rw [h₁,h₂,h₃,h₄]
  change σ (β g⁻¹ (L a)) (v g) = U (ρ (α g⁻¹ a) (W (v g)))
  rw [hL]
  rfl

include hL in
omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
  [α.PreservesStar] [β.PreservesStar] [InnerRegular μ] in
theorem regular_pointwise_sandwich (f : HaarCrossedProduct α μ) :
    (S).integratedHaar μ (show Lp B 1 μ from pointwise α β μ L f) =
      (U.compLpL 2 μ) * (R).integratedHaar μ (show Lp A 1 μ from f) * (W.compLpL 2 μ) := by
  apply ContinuousLinearMap.ext
  intro v
  let k := pointwise α β μ L f
  change (∫ g, (S).homogeneous g (k g) v ∂μ) =
    U.compLpL 2 μ (∫ g, (R).homogeneous g (f g) (W.compLpL 2 μ v) ∂μ)
  rw [← (U.compLpL 2 μ).integral_comp_comm ((R).integrable_homogeneous_apply μ f.integrable (W.compLpL 2 μ v))]
  apply integral_congr_ae
  filter_upwards [coe_pointwise α β μ L f] with g hg
  change k g = L (f g) at hg
  rw [hg]
  change (S).representation (L (f g)) (haarRegularShift (𝕜:=ℂ) μ g v) =
    U.compLpL 2 μ ((R).representation (f g) (haarRegularShift (𝕜:=ℂ) μ g (W.compLpL 2 μ v)))
  rw [regular_pointwise_diagonal α β μ ρ σ L U W hL,constantOp_shift μ]

include hL in
theorem norm_reduced_pointwise (hρ : Function.Injective ρ) (hσ : Function.Injective σ)
    (f : HaarCrossedProduct α μ) :
    ‖universalRegularHaarComparison β μ (pointwise α β μ L f)‖ ≤
      (‖U.compLpL 2 μ‖ * ‖W.compLpL 2 μ‖) * ‖universalRegularHaarComparison α μ f‖ := by
  change ‖(regularHaarRepresentation β μ (faithfulCoefficientRepresentation B)).integratedHaar μ
      (show Lp B 1 μ from pointwise α β μ L f)‖ ≤
    _ * ‖(regularHaarRepresentation α μ (faithfulCoefficientRepresentation A)).integratedHaar μ (show Lp A 1 μ from f)‖
  rw [norm_haarRegular_eq_of_faithful β μ (faithfulCoefficientRepresentation B)
    (faithfulCoefficientRepresentation_injective B) σ hσ,
    norm_haarRegular_eq_of_faithful α μ (faithfulCoefficientRepresentation A)
      (faithfulCoefficientRepresentation_injective A) ρ hρ,
    regular_pointwise_sandwich α β μ ρ σ L U W hL]
  calc
    _ ≤ (‖U.compLpL 2 μ‖ * ‖(R).integratedHaar μ (show Lp A 1 μ from f)‖) * ‖W.compLpL 2 μ‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by ring

end Bost.Criterion.Haar
