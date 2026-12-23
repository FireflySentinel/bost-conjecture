module

public import Bost.LocallyCompact.HaarWeightedAlgebra
public import Bost.LocallyCompact.HaarCompactApproximation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set Topology
open Bost.Analytic
open scoped Classical

namespace Bost.LocallyCompact

variable {G A : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℝ A] {μ : Measure G}

theorem integrable_weightedRepresentative_of_hasCompactSupport (L : ContinuousLength G) {f : G → A}
    (hf : Integrable f μ) (hK : HasCompactSupport f) : Integrable (weightedRepresentative L f) μ := by
  have he : Continuous L.weight := Real.continuous_exp.comp L.continuous_toFun
  obtain ⟨M, hM⟩ := hK.bddAbove_image he.continuousOn
  refine (hf.norm.const_mul (max M 0)).mono' (he.aestronglyMeasurable.smul hf.1) (ae_of_all μ fun g => ?_)
  change ‖L.weight g • f g‖ ≤ max M 0 * ‖f g‖
  by_cases h : g ∈ tsupport f
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ L.weight g from (Real.exp_pos (L g)).le)]
    exact mul_le_mul_of_nonneg_right ((hM (mem_image_of_mem L.weight h)).trans (le_max_left _ _)) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport h, smul_zero, norm_zero, mul_zero]

def dividedLength (L : ContinuousLength G) (n : ℕ) : ContinuousLength G :=
  L.scale (1 / ((n : ℝ) + 1)) (by positivity)

omit [MeasurableSpace G] [BorelSpace G] in
theorem dividedLength_apply (L : ContinuousLength G) (n : ℕ) (g : G) :
    dividedLength L n g = L g / ((n : ℝ) + 1) := by
  change (1 / ((n : ℝ) + 1)) * L g = _
  rw [mul_comm, mul_one_div]

omit [MeasurableSpace G] [BorelSpace G] in
theorem dividedLength_le (L : ContinuousLength G) (n : ℕ) (g : G) : dividedLength L n g ≤ L g := by
  rw [dividedLength_apply]
  exact div_le_self (L.nonneg g) (le_add_of_nonneg_left (Nat.cast_nonneg n))

theorem tendsto_integral_norm_weighted_sub (L : ContinuousLength G) {f : G → A}
    (hf : Integrable f μ) (hw : Integrable (weightedRepresentative L f) μ) :
    Tendsto (fun n => ∫ g, ‖weightedRepresentative (dividedLength L n) f g - f g‖ ∂μ) atTop (𝓝 0) := by
  have hc (n : ℕ) : Continuous (dividedLength L n).weight := Real.continuous_exp.comp (dividedLength L n).continuous_toFun
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun n g => ‖weightedRepresentative (dividedLength L n) f g - f g‖)
    (f := fun _ => (0 : ℝ)) (fun g => ‖weightedRepresentative L f g‖) ?_ ?_ hw.norm ?_
  · simpa only [integral_zero] using h
  · exact Eventually.of_forall fun n => (((hc n).aestronglyMeasurable.smul hf.1).sub hf.1).norm
  · exact Eventually.of_forall fun n => ae_of_all μ fun g => by
      have h₁ : 1 ≤ (dividedLength L n).weight g := Real.one_le_exp_iff.mpr ((dividedLength L n).nonneg g)
      have h₂ : (dividedLength L n).weight g ≤ L.weight g := Real.exp_le_exp.mpr (dividedLength_le L n g)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      change ‖(dividedLength L n).weight g • f g - f g‖ ≤ ‖L.weight g • f g‖
      have he : (dividedLength L n).weight g • f g - f g = ((dividedLength L n).weight g - 1) • f g := by
        rw [sub_smul, one_smul]
      rw [he, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (show 0 ≤ L.weight g from (Real.exp_pos (L g)).le)]
      exact mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans h₂) (norm_nonneg _)
  · apply ae_of_all
    intro g
    have ht := L.scaled_weight_tendstoUniformlyOn_one (K := {g}) isCompact_singleton
    have hg : Tendsto (fun n => (dividedLength L n).weight g) atTop (𝓝 1) := by
      simpa only [dividedLength_apply, ContinuousLength.weight] using ht.tendsto_at (mem_singleton g)
    have hs : Tendsto (fun _ : ℕ => f g) atTop (𝓝 (f g)) := tendsto_const_nhds
    have h := ((hg.smul hs).sub hs).norm
    simpa only [weightedRepresentative, one_smul, sub_self, norm_zero] using h

section Algebra

open WeightedHaarCrossedProduct

variable {𝕜 : Type*} [RCLike 𝕜] [IsTopologicalGroup G] [SecondCountableTopology G]
  [NormedSpace 𝕜 A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] [IsMulLeftInvariant μ] [SFinite μ]

theorem tendsto_norm_dividedLength (L : ContinuousLength G) (a : WeightedHaarCrossedProduct α μ L) :
    Tendsto (fun n => ‖weightInclusion (dividedLength_le L n) a‖) atTop (𝓝 ‖toUnweighted a‖) := by
  let f := unweight L a
  have hf : Integrable f μ := integrable_unweight a.integrable
  have hL : Integrable (weightedRepresentative L f) μ := by
    simpa only [f, weightedRepresentative_unweight] using a.integrable
  let w (n : ℕ) : Lp A 1 μ := weightInclusion (dividedLength_le L n) a
  let u : Lp A 1 μ := toUnweighted a
  have hsub (n : ℕ) : ‖w n - u‖ = ∫ g, ‖weightedRepresentative (dividedLength L n) f g - f g‖ ∂μ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (w n) u, weightInclusion_coe (dividedLength_le L n) a,
      toUnweighted_coe a] with g hs hw hu
    rw [hs, Pi.sub_apply]
    change ‖(w n) g - u g‖ = _
    exact congrArg norm (congrArg₂ Sub.sub hw hu)
  have h : Tendsto (fun n => ‖w n - u‖) atTop (𝓝 0) := by
    simpa only [hsub] using tendsto_integral_norm_weighted_sub L hf hL
  have he : Tendsto w atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_eq_norm] using h
  exact he.norm

theorem denseRange_forgetWeight [LocallyCompactSpace G] [T2Space G] (L : ContinuousLength G) :
    DenseRange (forgetWeight (α := α) (μ := μ) (L := L)) := by
  apply (dense_compactlySupportedHaar (α := α) (μ := μ)).mono
  rintro _ ⟨f, hf, hK, rfl⟩
  let hw := integrable_weightedRepresentative_of_hasCompactSupport L hf hK
  exact ⟨ofIntegrable f hw, toUnweighted_ofIntegrable f hf hw⟩

end Algebra

end Bost.LocallyCompact
