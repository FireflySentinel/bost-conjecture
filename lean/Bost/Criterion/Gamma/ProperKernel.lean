module

public import Bost.Criterion.Gamma.Substitution
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set Topology
open scoped ENNReal NNReal ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)

local notation "B" => D.alg.carrier
local notation "L2" => Lp D.alg.carrier 2 μ

local instance properKernelCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

def pairCLM (S : Space μ D) : Space μ D →L[ℂ] B :=
  LinearMap.mkContinuous
    { toFun := fun T => pair μ D S T
      map_add' := fun x y => (coeffModule μ D).inner_add S x y
      map_smul' := fun r x => (coeffModule μ D).inner_smul r S x }
    ‖S‖ (fun T => (coeffModule μ D).inner_bound S T)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem pairCLM_apply (S T : Space μ D) : pairCLM μ D S T = pair μ D S T := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem eq_of_pair_columnIn {x y : Space μ D}
    (h : ∀ η : L2, pair μ D (columnIn μ D η) x = pair μ D (columnIn μ D η) y) : x = y := by
  have hz (η : L2) : pair μ D (columnIn μ D η) (x-y) = 0 := by
    rw [← pairCLM_apply, map_sub, pairCLM_apply, pairCLM_apply, h, sub_self]
  have hc : Continuous fun S : Space μ D => pair μ D S (x-y) :=
    (continuous_pair μ D).comp (continuous_id.prodMk continuous_const)
  have h₁ : pair μ D (x-y) (x-y) = 0 :=
    isClosed_property (denseRange_columnIn μ D) (isClosed_eq hc continuous_const) hz (x-y)
  have h₂ : ‖x-y‖^2 = 0 := by
    have h₃ := (coeffModule μ D).inner_norm (x-y)
    change ‖pair μ D (x-y) (x-y)‖ = ‖x-y‖^2 at h₃
    rw [← h₃, h₁, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h₂))

omit [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular] in
theorem measurePreserving_shear :
    MeasurePreserving (fun z : G × G => (z.1, z.1⁻¹ * z.2)) (μ.prod μ) (μ.prod μ) :=
  measurePreserving_prod_inv_mul μ μ

omit [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular] in
theorem integrable_convolution_bound (u : G → ℂ) (hu : Integrable u μ) (ξ : L2) :
    Integrable (fun z : G × G => ‖u z.1‖ * ‖ξ (z.1⁻¹ * z.2)‖^2) (μ.prod μ) := by
  have h₁ : Integrable (fun s => ‖ξ s‖^2) μ := (Lp.memLp ξ).integrable_norm_pow two_ne_zero
  have h₂ : Integrable (fun z : G × G => ‖u z.1‖ * ‖ξ z.2‖^2) (μ.prod μ) := hu.norm.mul_prod h₁
  exact (measurePreserving_shear μ).integrable_comp_of_integrable h₂

omit [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular] in
theorem aestronglyMeasurable_shear (ξ : L2) :
    AEStronglyMeasurable (fun z : G × G => ξ (z.1⁻¹ * z.2)) (μ.prod μ) :=
  ((Lp.aestronglyMeasurable ξ).comp_snd (μ := μ)).comp_measurePreserving (measurePreserving_shear μ)

omit [LocallyCompactSpace G] [μ.InnerRegular] in
theorem ae_integrable_convolution (u : G → ℂ) (hu : Continuous u) (huc : HasCompactSupport u)
    {C : Set G} (hC : IsCompact C) (ξ : L2) :
    ∀ᵐ t ∂μ, t ∈ C → Integrable (fun g => u g • ξ (g⁻¹ * t)) μ := by
  have hui : Integrable u μ := hu.integrable_of_hasCompactSupport huc
  have hCi : Integrable (C.indicator fun _ => (1:ℝ)) μ :=
    (integrableOn_const (hC.measure_lt_top (μ := μ)).ne).integrable_indicator
      hC.isClosed.measurableSet
  have hm : AEStronglyMeasurable (fun z : G × G => C.indicator (fun _ => (1:ℝ)) z.2 •
      (u z.1 • ξ (z.1⁻¹ * z.2))) (μ.prod μ) :=
    (hCi.aestronglyMeasurable.comp_snd (μ := μ)).smul
      ((hu.comp continuous_fst).aestronglyMeasurable.smul (aestronglyMeasurable_shear μ D ξ))
  have h : Integrable (fun z : G × G => C.indicator (fun _ => (1:ℝ)) z.2 •
      (u z.1 • ξ (z.1⁻¹ * z.2))) (μ.prod μ) := by
    refine ((hui.norm.mul_prod hCi).add (integrable_convolution_bound μ D u hui ξ)).mono' hm
      (Eventually.of_forall fun z => ?_)
    change _ ≤ ‖u z.1‖ * C.indicator (fun _ => (1:ℝ)) z.2 + ‖u z.1‖ * ‖ξ (z.1⁻¹ * z.2)‖^2
    by_cases hz : z.2 ∈ C
    · rw [indicator_of_mem hz, one_smul, norm_smul, mul_one]
      have h : ‖ξ (z.1⁻¹ * z.2)‖ ≤ 1 + ‖ξ (z.1⁻¹ * z.2)‖^2 := by
        nlinarith [sq_nonneg (‖ξ (z.1⁻¹ * z.2)‖ - 1), norm_nonneg (ξ (z.1⁻¹ * z.2))]
      exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)
    · rw [indicator_of_notMem hz, zero_smul, norm_zero, mul_zero, zero_add]
      positivity
  filter_upwards [h.prod_left_ae] with t ht htC
  simpa only [indicator_of_mem htC, one_smul] using ht

end Bost.Criterion.Gamma.Regular
