module

public import Bost.LocallyCompact.HaarLinkingVectors
public import Bost.LocallyCompact.HaarDescentLeftAdjoint
public import Bost.LocallyCompact.HaarFunctoriality

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact


variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "V" => E.hilbert.V
local notation "L" => E.linkingModule.CompactEndomorphismAlgebra
local notation "λ₀" => E.linkingModule.compactAction
local notation "ρΔ" => faithfulCoefficientRepresentation L
local notation "regularLinking" => CovariantRepresentation.integratedHaarAlgHom
  (haarRegularCovariant λ₀ μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρΔ))
    (NonUnitalStarAlgHom.norm_apply_le (ρΔ))) μ

def linkingCoefficientCompactCLM : B →L[ℂ] L :=
  ({ toFun := E.linkingCoefficientCompact
     map_add' := map_add E.linkingCoefficientCompact
     map_smul' := map_smul E.linkingCoefficientCompact } : B →ₗ[ℂ] L).mkContinuous 1
       (fun b => (E.norm_linkingCoefficientCompact b).le.trans_eq (one_mul _).symm)

def haarLinkingCoefficientHom : HaarCrossedProduct β μ →ₙₐ[ℂ] HaarCrossedProduct λ₀ μ :=
  HaarCrossedProduct.mapCoefficients E.linkingCoefficientCompact.toNonUnitalAlgHom
    E.linkingCoefficientCompactCLM.continuous (fun g b => (E.linkingCoefficientCompact_equivariant g b).symm)

omit [T2Space G] [LocallyCompactSpace G] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ ℂ E.hilbert.V] [μ.InnerRegular] in
theorem haarLinkingCoefficientHom_ae (b : HaarCrossedProduct β μ) :
    (E.haarLinkingCoefficientHom μ b : G → L) =ᵐ[μ] fun g => E.linkingCoefficientCompact (b g) :=
  HaarCrossedProduct.coe_mapCoefficients _ _ _ b

omit [E.StronglyContinuous] in
omit [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V] in
private theorem linkingConvolution_pairing (x y : Lp V 1 μ) :
    twistedConvolution λ₀ μ
        (starRepresentative λ₀ (fun g => E.linkingCreationCompact (x g)))
        (fun g => E.linkingCreationCompact (y g)) =ᵐ[μ]
      fun h => E.linkingCoefficientCompact (E.haarPairing μ x y h) := by
  let C := E.linkingCoefficientCompactCLM
  filter_upwards [(E.integrable_haarPairingKernel μ (L1.integrable_coeFn x) (L1.integrable_coeFn y)).prod_left_ae]
    with h hh
  let P (g : G) := C (E.haarPairingKernel x y (g,h))
  change (∫ g, convolutionKernel λ₀
      (starRepresentative λ₀ (fun g => E.linkingCreationCompact (x g))) (fun g => E.linkingCreationCompact (y g)) (g,h) ∂μ) =
    C (∫ g, E.haarPairingKernel x y (g,h) ∂μ)
  rw [← C.integral_comp_comm hh]
  change _ = ∫ g, P g ∂μ
  rw [← integral_modular_smul_comp_inv μ P]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    change ((modularCharacter g : ℝ) • (λ₀) g (star (E.linkingCreationCompact (x g⁻¹)))) *
      (λ₀) g (E.linkingCreationCompact (y (g⁻¹*h))) =
      (modularCharacter g : ℝ) • E.linkingCoefficientCompact
        (β (g⁻¹)⁻¹ (E.hilbert.inner (x g⁻¹) (y (g⁻¹*h))))
    rw [smul_mul_assoc, ← map_mul, E.linkingCreationCompact_inner, inv_inv, E.linkingCoefficientCompact_equivariant]

omit [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V] in
theorem haarLinkingCoefficients_star_mul (x y : Lp V 1 μ) :
    star (E.haarLinkingCoefficients μ x) * E.haarLinkingCoefficients μ y =
      E.haarLinkingCoefficientHom μ (E.haarL1Pairing μ x y) := by
  apply HaarCrossedProduct.ext
  have hx := (HaarCrossedProduct.coe_star λ₀ μ (E.haarLinkingCoefficients μ x)).trans
    (starRepresentative_congr λ₀ μ (E.haarLinkingCoefficients_ae μ x))
  refine ((HaarCrossedProduct.coe_mul _ _).trans (twistedConvolution_congr λ₀ μ hx
    (E.haarLinkingCoefficients_ae μ y))).trans ((E.linkingConvolution_pairing μ x y).trans ?_)
  exact ((E.haarLinkingCoefficientHom_ae μ (E.haarL1Pairing μ x y)).trans
    ((E.haarL1Pairing_ae μ x y).fun_comp E.linkingCoefficientCompact)).symm

omit [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V] in
theorem reducedHaarLinkingVector_star_mul (x y : Lp V 1 μ) :
    star (E.reducedHaarLinkingVector μ x).val * (E.reducedHaarLinkingVector μ y).val =
      (regularLinking) (E.haarLinkingCoefficientHom μ (E.haarL1Pairing μ x y)) := by
  let ρ := faithfulCoefficientRepresentation L
  let hρ := NonUnitalStarAlgHom.norm_apply_le ρ
  let R := (haarRegularCovariant λ₀ μ ρ.toNonUnitalAlgHom hρ).integratedHaarAlgHom μ
  change star (R (E.haarLinkingCoefficients μ x)) * R (E.haarLinkingCoefficients μ y) =
    R (E.haarLinkingCoefficientHom μ (E.haarL1Pairing μ x y))
  have hs : R (star (E.haarLinkingCoefficients μ x)) = star (R (E.haarLinkingCoefficients μ x)) :=
    haarRegularIntegrated_star λ₀ μ ρ.toNonUnitalAlgHom hρ (map_star ρ) _
  rw [← hs, ← map_mul R, E.haarLinkingCoefficients_star_mul]

def linkingCreationCompactCLM : V →L[ℂ] L :=
  ({ toFun := E.linkingCreationCompact
     map_add' x y := E.linkingModule.compactEndomorphism_injective (map_add E.hilbert.linkingCreationIsometry x y)
     map_smul' r x := E.linkingModule.compactEndomorphism_injective (map_smul E.hilbert.linkingCreationIsometry r x) } :
    V →ₗ[ℂ] L).mkContinuous 1 (fun x => (E.norm_linkingCreationCompact x).le.trans_eq (one_mul _).symm)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
omit [TopologicalSpace G] in
theorem linkingCreationCompact_real_smul (r : ℝ) (x : V) :
    E.linkingCreationCompact (r • x) = r • E.linkingCreationCompact x :=
  LinearMapClass.map_smul_of_tower E.linkingCreationCompactCLM r x

omit [T2Space G] [LocallyCompactSpace G] [E.StronglyContinuous] [μ.InnerRegular] in
omit [IsScalarTower ℝ ℂ E.hilbert.V] in
private theorem linkingConvolution_right (x : Lp V 1 μ) (b : HaarCrossedProduct β μ) :
    twistedConvolution λ₀ μ (fun g => E.linkingCreationCompact (x g)) (fun g => E.linkingCoefficientCompact (b g)) =ᵐ[μ]
      fun h => E.linkingCreationCompact (E.haarRight μ x b h) := by
  let C := E.linkingCreationCompactCLM
  filter_upwards [(E.integrable_haarRightKernel μ (L1.integrable_coeFn x) b.integrable).prod_left_ae] with h hh
  change (∫ g, convolutionKernel λ₀ (fun g => E.linkingCreationCompact (x g))
    (fun g => E.linkingCoefficientCompact (b g)) (g,h) ∂μ) = C (∫ g, E.haarRightKernel x b (g,h) ∂μ)
  rw [← C.integral_comp_comm hh]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    change E.linkingCreationCompact (x g) * (λ₀) g (E.linkingCoefficientCompact (b (g⁻¹*h))) =
      E.linkingCreationCompact (E.hilbert.right (β g (b (g⁻¹*h))) (x g))
    rw [E.linkingCoefficientCompact_equivariant, E.linkingCreationCompact_right]

omit [T2Space G] [LocallyCompactSpace G] [IsScalarTower ℝ ℂ E.hilbert.V] [μ.InnerRegular] in
theorem haarLinkingCoefficients_right (x : Lp V 1 μ) (b : HaarCrossedProduct β μ) :
    E.haarLinkingCoefficients μ (E.haarL1Right μ x b) =
      E.haarLinkingCoefficients μ x * E.haarLinkingCoefficientHom μ b := by
  apply HaarCrossedProduct.ext
  have h := (E.haarLinkingCoefficients_ae μ (E.haarL1Right μ x b)).trans
    ((E.haarL1Right_ae μ x b).fun_comp E.linkingCreationCompact)
  exact h.trans ((E.linkingConvolution_right μ x b).symm.trans
    (((HaarCrossedProduct.coe_mul _ _).trans (twistedConvolution_congr λ₀ μ
      (E.haarLinkingCoefficients_ae μ x) (E.haarLinkingCoefficientHom_ae μ b))).symm))

end Bost.Analytic.EquivariantHilbertModule
