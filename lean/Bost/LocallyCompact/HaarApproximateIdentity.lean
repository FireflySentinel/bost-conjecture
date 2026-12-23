module

public import Bost.LocallyCompact.HaarWeightLimit
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal
open Bost.Analytic

namespace Bost.LocallyCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

theorem exists_haarProbabilityDensity {U : Set G} (hU : IsOpen U) (h1 : (1 : G) ∈ U) :
    ∃ f : C(G, ℝ), HasCompactSupport f ∧ tsupport f ⊆ U ∧ (∀ x, 0 ≤ f x) ∧
      (∫ x, f x ∂μ) = 1 := by
  obtain ⟨K, hK, h1K, hKU⟩ := exists_compact_subset hU h1
  obtain ⟨f, hfone, hfzero, hf, hfI⟩ := exists_continuous_one_zero_of_isCompact
    (s := {(1 : G)}) (t := (interior K)ᶜ) isCompact_singleton isOpen_interior.isClosed_compl (by simp [h1K])
  have hf0 (x : G) : 0 ≤ f x := (hfI x).1
  have hmass : 0 < ∫ x, f x ∂μ :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hf hf0 (by
      change f 1 ≠ 0
      rw [hfone (mem_singleton 1)]
      exact one_ne_zero)
  let p : C(G, ℝ) := ⟨fun x => (∫ y, f y ∂μ)⁻¹ * f x, continuous_const.mul f.continuous⟩
  have hp0 (x : G) (hx : x ∉ K) : p x = 0 := by
    have hx' : x ∈ (interior K)ᶜ := fun hi => hx (interior_subset hi)
    change (∫ y, f y ∂μ)⁻¹ * f x = 0
    rw [hfzero hx']
    exact mul_zero _
  have hsub : tsupport p ⊆ K := hK.isClosed.closure_subset_iff.mpr fun x hx =>
    by_contra fun hn => hx (hp0 x hn)
  refine ⟨p, hK.of_isClosed_subset isClosed_closure hsub, hsub.trans hKU,
    fun x => mul_nonneg (inv_nonneg.mpr hmass.le) (hf0 x), ?_⟩
  change (∫ x, (∫ y, f y ∂μ)⁻¹ * f x ∂μ) = 1
  rw [integral_const_mul, inv_mul_cancel₀ hmass.ne']

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem tendsto_weightedHaarDistance_of_compactSupport (L : ContinuousLength G)
    (F : G × G → V) (hF : Continuous F) (g₀ : G) {D : Set G} (hD : IsCompact D)
    (hSupp : ∀ᶠ g in 𝓝 g₀, ∀ h ∉ D, F (g,h) = 0) :
    Tendsto (fun g => ∫ h, ‖L.weight h • (F (g,h) - F (g₀,h))‖ ∂μ) (𝓝 g₀) (𝓝 0) := by
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds g₀
  let R (z : G × G) := ‖L.weight z.2 • (F z - F (g₀,z.2))‖
  have hR : Continuous R := (((Real.continuous_exp.comp L.continuous_toFun).comp continuous_snd).smul
    (hF.sub (hF.comp (continuous_const.prodMk continuous_snd)))).norm
  obtain ⟨C, hC⟩ := (hK.prod hD).bddAbove_image hR.continuousOn
  have hs₀ := hSupp.self_of_nhds
  have hcont : ContinuousAt (fun g => ∫ h, R (g,h) ∂μ) g₀ := by
    apply continuousAt_of_dominated (bound := D.indicator (fun _ => max C 0))
    · exact Eventually.of_forall fun g => (hR.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [hKn, hSupp] with g hg hs
      apply ae_of_all
      intro h
      by_cases hd : h ∈ D
      · rw [Set.indicator_of_mem hd, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact (hC (mem_image_of_mem R ⟨hg, hd⟩)).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hd]
        simp [R, hs h hd, hs₀ h hd]
    · exact (integrableOn_const (C := max C 0) (hD.measure_lt_top (μ := μ)).ne).integrable_indicator
        hD.isClosed.measurableSet
    · exact ae_of_all _ fun h => (hR.comp (continuous_id.prodMk continuous_const)).continuousAt
  have h0 : (∫ h, R (g₀,h) ∂μ) = 0 := by simp [R]
  simpa only [R, h0] using hcont.tendsto

theorem tendsto_weightedLeftTranslation (L : ContinuousLength G) {f : G → V}
    (hf : Continuous f) (hK : HasCompactSupport f) :
    Tendsto (fun g => ∫ h, ‖L.weight h • (f (g⁻¹ * h) - f h)‖ ∂μ) (𝓝 (1 : G)) (𝓝 0) := by
  obtain ⟨K, hK', hKn⟩ := exists_compact_mem_nhds (1 : G)
  have hs : ∀ᶠ g in 𝓝 (1 : G), ∀ h ∉ K * tsupport f, f (g⁻¹ * h) = 0 := by
    filter_upwards [hKn] with g hg
    intro h hh
    apply image_eq_zero_of_notMem_tsupport
    exact fun hz => hh ⟨g, hg, g⁻¹ * h, hz, mul_inv_cancel_left g h⟩
  have h := tendsto_weightedHaarDistance_of_compactSupport μ L (fun z => f (z.1⁻¹ * z.2))
    (hf.comp (continuous_fst.inv.mul continuous_snd)) 1 (hK'.mul hK) hs
  simpa only [inv_one, one_mul] using h

theorem exists_haarAverage_close [CompleteSpace V] [SFinite μ] (F : G × G → V) (hF : Continuous F)
    {K D : Set G} (hK : IsCompact K) (hKn : K ∈ 𝓝 (1 : G)) (hD : IsCompact D)
    (hS : ∀ g ∈ K, ∀ h ∉ D, F (g,h) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : C(G, ℝ), HasCompactSupport p ∧ tsupport p ⊆ K ∧ (∀ g, 0 ≤ p g) ∧
      (∫ g, p g ∂μ) = 1 ∧
      (∫ h, ‖(∫ g, p g • F (g,h) ∂μ) - F (1,h)‖ ∂μ) ≤ ε := by
  have h1K : (1 : G) ∈ K := mem_of_mem_nhds hKn
  have heK : ∀ᶠ g in 𝓝 (1 : G), g ∈ K := hKn
  have hlimit := tendsto_weightedHaarDistance_of_compactSupport μ ContinuousLength.zero F hF 1 hD
    (heK.mono hS)
  have hb : ∀ᶠ g in 𝓝 (1 : G), (∫ h, ‖F (g,h) - F (1,h)‖ ∂μ) < ε := by
    simpa only [ContinuousLength.weight_zero, one_smul] using (tendsto_order.mp hlimit).2 ε hε
  obtain ⟨U, hU, hUo, h1U⟩ := mem_nhds_iff.mp (heK.and hb)
  obtain ⟨p, hp, hpU, hp0, hp1⟩ := exists_haarProbabilityDensity μ hUo h1U
  have hpK : tsupport p ⊆ K := fun g hg => (hU (hpU hg)).1
  let Y (a : G × G) := p a.1 • (F a - F (1,a.2))
  have hYc : Continuous Y := (p.continuous.comp continuous_fst).smul
    (hF.sub (hF.comp (continuous_const.prodMk continuous_snd)))
  have hY0 {a : G × G} (ha : a ∉ K ×ˢ D) : Y a = 0 := by
    by_cases h : a.1 ∈ K
    · have ha' : a.2 ∉ D := fun hd => ha ⟨h,hd⟩
      simp only [Y, hS a.1 h a.2 ha', hS 1 h1K a.2 ha', sub_self, smul_zero]
    · have hp' : p a.1 = 0 := image_eq_zero_of_notMem_tsupport (fun h' => h (hpK h'))
      simp [Y, hp']
  have hY : Integrable Y (μ.prod μ) := hYc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro' (hK.prod hD) (hK.prod hD).isClosed (fun _ => hY0))
  have hpint : Integrable p μ := p.continuous.integrable_of_hasCompactSupport hp
  have heq (h : G) : (∫ g, p g • F (g,h) ∂μ) - F (1,h) = ∫ g, Y (g,h) ∂μ := by
    have hFint : Integrable (fun g => p g • F (g,h)) μ :=
      ((p.continuous).smul (hF.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro' hp isClosed_closure (fun g hg => by
          change p g • F (g,h) = 0
          rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]))
    simp only [Y, smul_sub]
    rw [integral_sub hFint (hpint.smul_const _), integral_smul_const, hp1, one_smul]
  refine ⟨p, hp, hpK, hp0, hp1, ?_⟩
  simp only [heq]
  calc
    _ ≤ ∫ h, ∫ g, ‖Y (g,h)‖ ∂μ ∂μ := integral_mono hY.integral_prod_right.norm
      hY.norm.integral_prod_right (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ g, ∫ h, ‖Y (g,h)‖ ∂μ ∂μ := (integral_integral_swap hY.norm).symm
    _ ≤ ∫ g, p g * ε ∂μ := by
      apply integral_mono hY.norm.integral_prod_left (hpint.mul_const _)
      intro g
      change (∫ h, ‖Y (g,h)‖ ∂μ) ≤ p g * ε
      have hg : (∫ h, ‖Y (g,h)‖ ∂μ) = p g * ∫ h, ‖F (g,h) - F (1,h)‖ ∂μ := by
        simp only [Y, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp0 g), integral_const_mul]
      rw [hg]
      by_cases hg : g ∈ tsupport p
      · exact mul_le_mul_of_nonneg_left (hU (hpU hg)).2.le (hp0 g)
      · rw [image_eq_zero_of_notMem_tsupport hg, zero_mul, zero_mul]
    _ = ε := by rw [integral_mul_const, hp1, one_mul]

end Bost.LocallyCompact
