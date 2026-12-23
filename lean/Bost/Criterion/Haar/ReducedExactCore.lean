module

public import Bost.LocallyCompact.HaarReducedFunctoriality
public import Bost.LocallyCompact.HaarSplitExact

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap

namespace Bost.LocallyCompact

universe u v

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.StronglyContinuous] [β.StronglyContinuous] [α.PreservesStar] [β.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]


theorem norm_universalReducedHaarMap_of_injective (f : A →⋆ₙₐ[ℂ] B)
    (hf : ∀ g a, f (α g a) = β g (f a)) (hi : Function.Injective f)
    (x : UniversalReducedHaarCrossedProduct α μ) :
    ‖universalReducedHaarMap μ f hf x‖ = ‖x‖ := by
  let ρ := faithfulCoefficientRepresentation A
  let σ := (faithfulCoefficientRepresentation B).comp f
  have hρ : Function.Injective ρ := faithfulCoefficientRepresentation_injective A
  have hσ : Function.Injective σ := (faithfulCoefficientRepresentation_injective B).comp hi
  have hIso : ∀ x : UniversalReducedHaarCrossedProduct α μ,
      ‖haarReducedRegularComparison α μ ρ σ hρ x‖ = ‖x‖ := by
    apply isClosed_property (denseRange_universalRegularHaarComparison α μ)
      (isClosed_eq (continuous_haarReducedRegularComparison α μ ρ σ hρ).norm continuous_norm)
    intro a
    change ‖haarReducedRegularComparison α μ ρ σ hρ (regularComparisonLinear α μ ρ a)‖ =
      ‖regularComparisonLinear α μ ρ a‖
    rw [haarReducedRegularComparison_apply]
    exact le_antisymm (comparison_norm_le α μ ρ σ hρ a) (comparison_norm_le α μ σ ρ hσ a)
  change ‖reducedRegularCoefficientMap μ f hf (faithfulCoefficientRepresentation B)
    (haarReducedRegularComparison α μ ρ σ hρ x)‖ = ‖x‖
  rw [norm_reducedRegularCoefficientMap,hIso]

variable {C : Type*} [PartialOrder B] [StarOrderedRing B] [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C]
    {γ : IsometricAction ℂ G C} [γ.StronglyContinuous] [γ.PreservesStar]
    (i : A →⋆ₙₐ[ℂ] B) (q : B →⋆ₙₐ[ℂ] C) (s : C →⋆ₙₐ[ℂ] B)
    (hi : ∀ g a, i (α g a) = β g (i a)) (hq : ∀ g b, q (β g b) = γ g (q b))
    (hs : ∀ g z, s (γ g z) = β g (s z))

local instance reducedExactCStarA : NonUnitalCStarAlgebra ↥(UniversalReducedHaarCrossedProduct α μ) :=
  universalReducedHaarCStarAlgebra α μ
local instance reducedExactCStarB : NonUnitalCStarAlgebra ↥(UniversalReducedHaarCrossedProduct β μ) :=
  universalReducedHaarCStarAlgebra β μ
local instance reducedExactCStarC : NonUnitalCStarAlgebra ↥(UniversalReducedHaarCrossedProduct γ μ) :=
  universalReducedHaarCStarAlgebra γ μ

local notation "Iᵣ" => universalReducedHaarMap μ i hi
local notation "Qᵣ" => universalReducedHaarMap μ q hq
local notation "Sᵣ" => universalReducedHaarMap μ s hs
local notation "Iₗ" => HaarCrossedProduct.mapCoefficients (μ := μ) i.toNonUnitalAlgHom (continuous_nonUnitalCStarHom i) hi
local notation "Qₗ" => HaarCrossedProduct.mapCoefficients (μ := μ) q.toNonUnitalAlgHom (continuous_nonUnitalCStarHom q) hq
local notation "Sₗ" => HaarCrossedProduct.mapCoefficients (μ := μ) s.toNonUnitalAlgHom (continuous_nonUnitalCStarHom s) hs

open HaarCrossedProduct

omit [PartialOrder C] [StarOrderedRing C] in
theorem reduced_split_zero (hInj : Function.Injective i) (hZero : ∀ a, q (i a) = 0)
    (a : UniversalReducedHaarCrossedProduct α μ) : Qᵣ (Iᵣ a) = 0 := by
  apply isClosed_property (denseRange_universalRegularHaarComparison α μ)
    (isClosed_eq ((continuous_universalReducedHaarMap μ q hq).comp
      (continuous_universalReducedHaarMap μ i hi)) continuous_const)
  intro f
  change Qᵣ (Iᵣ (universalRegularHaarComparison α μ f)) = 0
  rw [universalReducedHaarMap_apply μ i hi,universalReducedHaarMap_apply μ q hq]
  rw [mapCoefficients_split_zero (μ := μ) i.toNonUnitalAlgHom q.toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_map i hInj) (continuous_nonUnitalCStarHom q) hi hq hZero,map_zero]

theorem reduced_split_section (hSplit : ∀ z, q (s z) = z)
    (z : UniversalReducedHaarCrossedProduct γ μ) : Qᵣ (Sᵣ z) = z := by
  apply isClosed_property (denseRange_universalRegularHaarComparison γ μ)
    (isClosed_eq ((continuous_universalReducedHaarMap μ q hq).comp
      (continuous_universalReducedHaarMap μ s hs)) continuous_id)
  intro f
  change Qᵣ (Sᵣ (universalRegularHaarComparison γ μ f)) = universalRegularHaarComparison γ μ f
  rw [universalReducedHaarMap_apply μ s hs,universalReducedHaarMap_apply μ q hq]
  rw [mapCoefficients_split (μ := μ) q.toNonUnitalAlgHom s.toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom q) (continuous_nonUnitalCStarHom s) hq hs hSplit]

include hs in
private theorem reduced_split_dense_lift (hInj : Function.Injective i)
    (hZero : ∀ a, q (i a) = 0) (hSplit : ∀ z, q (s z) = z)
    (hLift : ∀ b, q b = 0 → ∃ a, i a = b) (f : HaarCrossedProduct β μ) :
    universalRegularHaarComparison β μ f - Sᵣ (Qᵣ (universalRegularHaarComparison β μ f)) ∈
      Set.range Iᵣ := by
  have hiNorm (a : A) : ‖i a‖ = ‖a‖ := NonUnitalStarAlgHom.norm_map i hInj a
  let sL : C →L[ℂ] B :=
    { toFun := s, map_add' := map_add s, map_smul' := map_smul s,
      cont := continuous_nonUnitalCStarHom s }
  let g := f - Sₗ (Qₗ f)
  have hg : Qₗ g = 0 := by
    change Qₗ (f - Sₗ (Qₗ f)) = 0
    rw [map_sub, mapCoefficients_split (μ := μ) q.toNonUnitalAlgHom s.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom q) (continuous_nonUnitalCStarHom s) hq hs hSplit, sub_self]
  obtain ⟨a, ha⟩ := exists_mapCoefficients_preimage_of_split (μ := μ)
    i.toNonUnitalAlgHom q.toNonUnitalAlgHom hiNorm (continuous_nonUnitalCStarHom q)
    hi hq sL hSplit hZero hLift g hg
  have hDense : Iᵣ (universalRegularHaarComparison α μ a) =
      universalRegularHaarComparison β μ (Iₗ a) := universalReducedHaarMap_apply μ i hi a
  have hImage := congrArg (universalRegularHaarComparison β μ) ha
  refine ⟨universalRegularHaarComparison α μ a, hDense.trans (hImage.trans ?_)⟩
  change universalRegularHaarComparison β μ (f - Sₗ (Qₗ f)) =
    universalRegularHaarComparison β μ f - Sᵣ (Qᵣ (universalRegularHaarComparison β μ f))
  have hqDense := universalReducedHaarMap_apply μ q hq f
  have hsDense := universalReducedHaarMap_apply μ s hs (Qₗ f)
  exact (map_sub (universalRegularHaarComparison β μ) f (Sₗ (Qₗ f))).trans
    (congrArg (universalRegularHaarComparison β μ f - ·)
      ((congrArg (Sᵣ) hqDense).trans hsDense).symm)

include hs in
theorem reduced_split_lift (hInj : Function.Injective i)
    (hZero : ∀ a, q (i a) = 0) (hSplit : ∀ z, q (s z) = z)
    (hLift : ∀ b, q b = 0 → ∃ a, i a = b)
    (b : UniversalReducedHaarCrossedProduct β μ) (hb : Qᵣ b = 0) :
    ∃ a, Iᵣ a = b := by
  have hiIso : Isometry Iᵣ :=
    AddMonoidHomClass.isometry_of_norm _ (norm_universalReducedHaarMap_of_injective μ i hi hInj)
  have hc : Continuous fun b : UniversalReducedHaarCrossedProduct β μ => b - Sᵣ (Qᵣ b) :=
    continuous_id.sub ((continuous_universalReducedHaarMap μ s hs).comp
      (continuous_universalReducedHaarMap μ q hq))
  have h : ∀ b : UniversalReducedHaarCrossedProduct β μ, b - Sᵣ (Qᵣ b) ∈ Set.range Iᵣ :=
    isClosed_property (denseRange_universalRegularHaarComparison β μ)
      (hiIso.isClosedEmbedding.isClosed_range.preimage hc)
      (reduced_split_dense_lift μ i q s hi hq hs hInj hZero hSplit hLift)
  have hb' := h b
  rwa [hb, map_zero, sub_zero] at hb'

end Bost.LocallyCompact
