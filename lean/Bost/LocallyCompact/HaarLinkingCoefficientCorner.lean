module

public import Bost.LocallyCompact.HaarLinkingCorners
public import Bost.LocallyCompact.EquivariantLinkingCoefficientCorner

@[expose] public section

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "D" => E.linkingModule
local notation "K" => E.linkingModule.CompactEndomorphismAlgebra
local notation "Y" => E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "λ₀" => E.linkingModule.compactAction
local notation "λ₁" => E.linkingModule.normContinuousEndomorphismAction
local notation "ι" => E.linkingModule.compactEndomorphismsInclusion
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "ρₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ)
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le (ρ)
local notation "P" => haarRegularCovariant λ₁ μ (ρₙ) (hρ)
local notation "ρ₀" => NonUnitalStarAlgHom.comp (ρ) (ι)
local notation "ρ₀ₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ₀)
local notation "hρ₀" => NonUnitalStarAlgHom.norm_apply_le (ρ₀)
local notation "P₀" => haarRegularCovariant λ₀ μ (ρ₀ₙ) (hρ₀)
local notation "ρB" => NonUnitalStarAlgHom.comp (ρ₀) E.linkingCoefficientCompact
local notation "ρBₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρB)
local notation "hρB" => NonUnitalStarAlgHom.norm_apply_le (ρB)
local notation "Pᵦ" => haarRegularCovariant β μ (ρBₙ) (hρB)
local notation "q₀" => CovariantRepresentation.representation (P) E.linkingSecondMultiplier
local notation "S" => E.reducedCompactLinkingAlgebra μ
local notation "U" => restrictedCoefficientCorner (q₀) (E.regularLinkingSecondProjection_star μ) S
local notation "H₀" => HaarL2 (H := faithfulCoefficientHilbert Y) μ


omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] in
theorem linkingBaseRepresentation_injective : Function.Injective (ρB) :=
  (faithfulCoefficientRepresentation_injective Y).comp
    ((AddMonoidHomClass.isometry_of_norm (ι) (D).norm_compactEndomorphismsInclusion).injective.comp
      (AddMonoidHomClass.isometry_of_norm E.linkingCoefficientCompact E.norm_linkingCoefficientCompact).injective)

def haarReducedLinkingBaseAlgebra :=
  reducedHaarStarSubalgebra β μ (ρBₙ) (hρB) (map_star (ρB))

omit [μ.InnerRegular] in
private theorem linkingBaseIntegrated (b : HaarCrossedProduct β μ) :
    (Pᵦ).integratedHaarAlgHom μ b = (P₀).integratedHaarAlgHom μ (E.haarLinkingCoefficientHom μ b) :=
  regularIntegrated_mapCoefficients μ E.linkingCoefficientCompact
    (fun g a => (E.linkingCoefficientCompact_equivariant g a).symm) (ρ₀) b

omit [T2Space G] [LocallyCompactSpace G] [μ.InnerRegular] in
private theorem linkingBaseCompression (f : HaarCrossedProduct λ₀ μ) :
    let b : HaarCrossedProduct β μ :=
      E.linkingCompressionCoefficient.compLpL 1 μ (show Lp K 1 μ from f)
    E.haarLinkingInclusion μ (E.haarLinkingCoefficientHom μ b) =
      compressHaarCoefficients λ₁ μ E.linkingSecondMultiplier E.linkingSecondMultiplier (E.haarLinkingInclusion μ f) := by
  let b : HaarCrossedProduct β μ := E.linkingCompressionCoefficient.compLpL 1 μ (show Lp K 1 μ from f)
  let q := E.linkingSecondMultiplier
  have hb : (b : G → B) =ᵐ[μ] fun g => E.linkingCompressionCoefficient (f g) :=
    E.linkingCompressionCoefficient.coeFn_compLpL (show Lp K 1 μ from f)
  apply HaarCrossedProduct.ext
  have h₁ := (E.haarLinkingInclusion_ae μ (E.haarLinkingCoefficientHom μ b)).trans
    ((E.haarLinkingCoefficientHom_ae μ b).trans (hb.fun_comp E.linkingCoefficientCompact) |>.fun_comp (ι))
  have h₂ := compressHaarCoefficients_ae λ₁ μ q q (E.haarLinkingInclusion μ f)
  filter_upwards [h₁,h₂,E.haarLinkingInclusion_ae μ f] with g hg hh hf
  change E.haarLinkingInclusion μ (E.haarLinkingCoefficientHom μ b) g =
    compressHaarCoefficients λ₁ μ q q (E.haarLinkingInclusion μ f) g
  rw [hg,hh,hf]
  exact (D).normContinuousEndomorphism_injective (E.linkingCompressionCoefficient_spec (f g))

private theorem linkingIntegratedBase_compression (f : HaarCrossedProduct λ₀ μ) :
    let b : HaarCrossedProduct β μ :=
      E.linkingCompressionCoefficient.compLpL 1 μ (show Lp K 1 μ from f)
    (Pᵦ).integratedHaarAlgHom μ b = (q₀) * (P₀).integratedHaarAlgHom μ f * (q₀) := by
  let b : HaarCrossedProduct β μ := E.linkingCompressionCoefficient.compLpL 1 μ (show Lp K 1 μ from f)
  change (Pᵦ).integratedHaarAlgHom μ b = _
  calc
    _ = (P₀).integratedHaarAlgHom μ (E.haarLinkingCoefficientHom μ b) := E.linkingBaseIntegrated μ b
    _ = (P).integratedHaarAlgHom μ (E.haarLinkingInclusion μ (E.haarLinkingCoefficientHom μ b)) :=
      regularIntegrated_mapCoefficients μ (ι) (D).compactEndomorphismsInclusion_equivariant (ρ) _
    _ = (P).integratedHaarAlgHom μ (compressHaarCoefficients λ₁ μ E.linkingSecondMultiplier
      E.linkingSecondMultiplier (E.haarLinkingInclusion μ f)) :=
      congrArg ((P).integratedHaarAlgHom μ) (E.linkingBaseCompression μ f)
    _ = (q₀) * (P).integratedHaarAlgHom μ (E.haarLinkingInclusion μ f) * (q₀) :=
      regularCompression_onHaar λ₁ μ (ρₙ) (hρ) _ _ E.linkingSecondMultiplier_fixed _
    _ = _ := congrArg (fun T => (q₀)*T*(q₀))
      (regularIntegrated_mapCoefficients μ (ι) (D).compactEndomorphismsInclusion_equivariant (ρ) f).symm

private theorem linkingBaseIntegrated_mem (b : HaarCrossedProduct β μ) :
    (Pᵦ).integratedHaarAlgHom μ b ∈ U := by
  rw [E.linkingBaseIntegrated μ]
  have h : compressHaarCoefficients λ₁ μ E.linkingSecondMultiplier E.linkingSecondMultiplier
      (E.haarLinkingInclusion μ (E.haarLinkingCoefficientHom μ b)) =
      E.haarLinkingInclusion μ (E.haarLinkingCoefficientHom μ b) := by
    let f := E.haarLinkingInclusion μ (E.haarLinkingCoefficientHom μ b)
    have h₀ := (E.haarLinkingInclusion_ae μ (E.haarLinkingCoefficientHom μ b)).trans
      ((E.haarLinkingCoefficientHom_ae μ b).fun_comp (ι))
    apply HaarCrossedProduct.ext
    filter_upwards [compressHaarCoefficients_ae λ₁ μ E.linkingSecondMultiplier E.linkingSecondMultiplier f,
      h₀] with g hg hf
    rw [hg,hf]
    apply (D).normContinuousEndomorphism_injective
    let C : (D).hilbert.adjointable := E.hilbert.linkingCoefficient (b g)
    change E.linkingSecondProjection * C * E.linkingSecondProjection = C
    rw [show E.linkingSecondProjection * C = C from E.linkingCoefficient_leftProjection (b g),
      show C * E.linkingSecondProjection = C from E.linkingCoefficient_rightProjection (b g)]
  have hh := congrArg ((P).integratedHaarAlgHom μ) h
  rw [regularCompression_onHaar λ₁ μ (ρₙ) (hρ) _ _ E.linkingSecondMultiplier_fixed] at hh
  let x := (P₀).integratedHaarAlgHom μ (E.haarLinkingCoefficientHom μ b)
  have hq : (q₀)*(q₀) = (q₀) := by rw [← map_mul,E.linkingSecondMultiplier_sq]
  have hz : x = (P).integratedHaarAlgHom μ (E.haarLinkingInclusion μ (E.haarLinkingCoefficientHom μ b)) :=
    regularIntegrated_mapCoefficients μ (ι) (D).compactEndomorphismsInclusion_equivariant (ρ) _
  have hx : (q₀)*x*(q₀) = x :=
    (congrArg (fun T => (q₀)*T*(q₀)) hz).trans (hh.trans hz.symm)
  refine ⟨subset_closure (mem_range_self _), ?_, ?_⟩
  · change (q₀)*x = x
    calc
      _ = (q₀)*((q₀)*x*(q₀)) := congrArg ((q₀)*·) hx.symm
      _ = (q₀)*x*(q₀) := by rw [← mul_assoc,← mul_assoc,hq]
      _ = _ := hx
  · change x*(q₀) = x
    calc
      _ = ((q₀)*x*(q₀))*(q₀) := congrArg (·*(q₀)) hx.symm
      _ = (q₀)*x*(q₀) := by rw [mul_assoc,hq]
      _ = _ := hx

theorem haarReducedLinkingBaseAlgebra_eq_corner : E.haarReducedLinkingBaseAlgebra μ = U := by
  apply SetLike.ext
  intro x
  constructor
  · intro hx
    have hclosed := isClosed_restrictedCoefficientCorner (q₀) (E.regularLinkingSecondProjection_star μ)
      S (E.isClosed_reducedCompactLinkingAlgebra μ)
    exact closure_minimal (range_subset_iff.mpr (E.linkingBaseIntegrated_mem μ)) hclosed hx
  · intro hx
    let C (z : H₀ →L[ℂ] H₀) := (q₀)*z*(q₀)
    have hC : Continuous C := (continuous_const.mul continuous_id).mul continuous_const
    have hclosed : IsClosed (E.haarReducedLinkingBaseAlgebra μ : Set (H₀ →L[ℂ] H₀)) := isClosed_closure
    have h : C x ∈ E.haarReducedLinkingBaseAlgebra μ := by
      apply closure_minimal _ (hclosed.preimage hC) (show x ∈ S from hx.1)
      rintro _ ⟨f,rfl⟩
      change (q₀) * (P₀).integratedHaarAlgHom μ f * (q₀) ∈ E.haarReducedLinkingBaseAlgebra μ
      rw [← E.linkingIntegratedBase_compression μ f]
      exact subset_closure (mem_range_self _)
    have hc : C x = x := by
      change (q₀)*x*(q₀) = x
      rw [hx.2.1,hx.2.2]
    simpa only [hc] using h

variable [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V]

theorem haarCompactLinkingRectangularVector_pairing (x y : Lp E.hilbert.V 1 μ) :
    star (E.haarCompactLinkingRectangularVector μ x).val * (E.haarCompactLinkingRectangularVector μ y).val =
      (Pᵦ).integratedHaarAlgHom μ (E.haarL1Pairing μ x y) := by
  rw [E.haarCompactLinkingRectangularVector_val μ x, E.haarCompactLinkingRectangularVector_val μ y,
    E.linkingBaseIntegrated μ, ← haarRegularIntegrated_star λ₀ μ (ρ₀ₙ) (hρ₀) (map_star (ρ₀)),
    ← map_mul, E.haarLinkingCoefficients_star_mul]

theorem haarCompactLinkingRectangularVector_right (x : Lp E.hilbert.V 1 μ) (b : HaarCrossedProduct β μ) :
    (E.haarCompactLinkingRectangularVector μ (E.haarL1Right μ x b)).val =
      (E.haarCompactLinkingRectangularVector μ x).val * (Pᵦ).integratedHaarAlgHom μ b := by
  rw [E.haarCompactLinkingRectangularVector_val μ (E.haarL1Right μ x b),
    E.haarCompactLinkingRectangularVector_val μ x,
    E.linkingBaseIntegrated μ b, ← map_mul, E.haarLinkingCoefficients_right]

end Bost.Analytic.EquivariantHilbertModule
