module

public import Bost.LocallyCompact.HaarRegularCoefficientMap

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.LocallyCompact

variable {G B H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ G B} [β.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))

local notation "hB" => NonUnitalStarAlgHom.norm_apply_le ρ
local notation "P" => haarRegularCovariant β μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ) (hB)

omit [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [β.StronglyContinuous]
    [μ.InnerRegular] [SFinite μ] in
theorem integrable_groupTranslation (g : G) (f : HaarCrossedProduct β μ) :
    Integrable (fun t => β g (f (g⁻¹*t))) μ := by
  have h := (measurePreserving_mul_left μ g⁻¹).integrable_comp_of_integrable f.integrable
  refine h.norm.mono' ((β.isometry g).continuous.comp_aestronglyMeasurable h.1) ?_
  exact ae_of_all _ fun t => by simp only [Function.comp_apply,β.norm_apply,le_refl]

def groupTranslationHaarL1 (g : G) (f : HaarCrossedProduct β μ) : HaarCrossedProduct β μ :=
  HaarCrossedProduct.ofIntegrable (fun t => β g (f (g⁻¹*t))) (integrable_groupTranslation μ g f)

omit [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [β.StronglyContinuous] [μ.InnerRegular] [SFinite μ] in
theorem groupTranslationHaarL1_ae (g : G) (f : HaarCrossedProduct β μ) :
    (groupTranslationHaarL1 μ g f : G → B) =ᵐ[μ] fun t => β g (f (g⁻¹*t)) :=
  HaarCrossedProduct.coe_ofIntegrable _ _

omit [T2Space G] [LocallyCompactSpace G] [μ.InnerRegular] [SFinite μ] [IsScalarTower ℝ ℂ H] in
private theorem regularTranslation_homogeneous (g t : G) (b : B) :
    (P).homogeneous (g*t) (β g b) = (P).group g * (P).homogeneous t b := by
  simp only [Analytic.CovariantRepresentation.homogeneous, map_mul, ← mul_assoc]
  rw [(P).covariant]

theorem regularGroupMultiplier_integrated (g : G) (f : HaarCrossedProduct β μ) :
    (P).integratedHaarAlgHom μ (groupTranslationHaarL1 μ g f) =
      (P).group g * (P).integratedHaarAlgHom μ f := by
  let F := groupTranslationHaarL1 μ g f
  apply ContinuousLinearMap.ext
  intro v
  let I (t : G) := (P).homogeneous t (F t) v
  change (∫ t, I t ∂μ) = (P).group g (∫ t, (P).homogeneous t (f t) v ∂μ)
  rw [← ((P).group g).integral_comp_comm ((P).integrable_homogeneous_apply μ f.integrable v)]
  have hint : (∫ t, I (g*t) ∂μ) = ∫ t, I t ∂μ := integral_mul_left_eq_self I g
  rw [← hint]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_mul_left μ g).quasiMeasurePreserving.ae
    (groupTranslationHaarL1_ae μ g f)] with t ht
  change F (g*t) = β g (f (g⁻¹*(g*t))) at ht
  change (P).homogeneous (g*t) (F (g*t)) v = (P).group g ((P).homogeneous t (f t) v)
  rw [ht, inv_mul_cancel_left, regularTranslation_homogeneous μ ρ]
  rfl

end Bost.LocallyCompact
