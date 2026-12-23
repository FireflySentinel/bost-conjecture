module

public import Bost.Criterion.Gamma.Compact

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

def convolutionWeight (u : G → ℂ) (t s : G) : ℂ := (((modularCharacter s : ℝ≥0) : ℝ) : ℂ) * u (t * s⁻¹)

omit [μ.InnerRegular] [SFinite μ] in
include μ in
theorem continuous_convolutionWeight (u : G → ℂ) (hu : Continuous u) :
    Continuous fun z : G × G => convolutionWeight u z.1 z.2 :=
  (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp
    ((continuous_modularCharacter μ).comp continuous_snd))).mul
    (hu.comp (continuous_fst.mul continuous_snd.inv))

omit [CompleteSpace E] in
theorem integral_convolutionWeight (u : G → ℂ) (hu : Continuous u) (ξ : G → E)
    (hξ : AEStronglyMeasurable ξ μ) (t : G) :
    (∫ g, u g • ξ (g⁻¹ * t) ∂μ) = ∫ s, convolutionWeight u t s • ξ s ∂μ := by
  let Φ : G → E := fun s => u (t * s⁻¹) • ξ s
  have h₁ : (∫ g, u g • ξ (g⁻¹ * t) ∂μ) = ∫ h, Φ h⁻¹ ∂μ := by
    rw [← integral_mul_left_eq_self (fun g => u g • ξ (g⁻¹ * t)) t]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only [Φ, mul_inv_rev, inv_mul_cancel_right, inv_inv]
  have hΦ : AEStronglyMeasurable Φ (μ.map fun g : G => g⁻¹) := by
    have h : AEStronglyMeasurable Φ μ :=
      ((hu.comp (continuous_const.mul continuous_inv)).aestronglyMeasurable).smul hξ
    rw [map_inv_eq_withDensity_modular μ]
    exact h.mono_ac (withDensity_absolutelyContinuous μ modularDensity)
  rw [h₁, ← integral_map measurable_inv.aemeasurable hΦ, map_inv_eq_withDensity_modular μ]
  change (∫ s, Φ s ∂μ.withDensity fun s => ((modularCharacter s : ℝ≥0) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul
    (continuous_modularCharacter μ).measurable Φ]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [convolutionWeight, Φ, mul_smul, NNReal.smul_def]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _

end Bost.Criterion.Gamma.Regular
