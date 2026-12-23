module

public import Bost.Lafforgue.Poincare.WeilBase
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

@[expose] public section

open Set Filter Topology MeasureTheory Function

namespace Bost.Lafforgue

section CompCLM

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [DecidableEq ι]

noncomputable def weilAltCLM :
    ContinuousMultilinearMap ℝ (fun _ : ι => E) F →L[ℝ] E [⋀^ι]→L[ℝ] F where
  toFun := ContinuousMultilinearMap.alternatization
  map_add' := map_add ContinuousMultilinearMap.alternatization
  map_smul' c f := by
    ext v
    simp only [ContinuousMultilinearMap.alternatization_apply_apply,
      ContinuousAlternatingMap.smul_apply, smul_apply,
      RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    exact smul_comm _ _ _
  cont := by
    rw [ContinuousAlternatingMap.isEmbedding_toContinuousMultilinearMap.continuous_iff]
    change Continuous (fun f : ContinuousMultilinearMap ℝ (fun _ : ι => E) F =>
      ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • f.domDomCongr σ)
    apply continuous_finsetSum
    intro σ _
    exact (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E F σ).continuous.const_smul _

theorem weilAltCLM_on (f : E [⋀^ι]→L[ℝ] F) :
    (((Fintype.card ι).factorial : ℝ)⁻¹) • weilAltCLM f.toContinuousMultilinearMap = f := by
  have hn : ((Fintype.card ι).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (Fintype.card ι)
  have h : weilAltCLM f.toContinuousMultilinearMap = ((Fintype.card ι).factorial : ℝ) • f := by
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    simpa only [weilAltCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousMultilinearMap.alternatization_apply_toAlternatingMap,
      ContinuousAlternatingMap.toAlternatingMap_smul, Nat.cast_smul_eq_nsmul] using
      AlternatingMap.coe_alternatization f.toAlternatingMap
  rw [h, smul_smul, inv_mul_cancel₀ hn, one_smul]

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {r : WithTop ℕ∞}

theorem contDiff_alt_iff {f : D → E [⋀^ι]→L[ℝ] F} :
    ContDiff ℝ r f ↔ ContDiff ℝ r (fun x => (f x).toContinuousMultilinearMap) := by
  constructor
  · intro hf
    exact (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).contDiff.comp hf
  · intro hf
    have := ((((Fintype.card ι).factorial : ℝ)⁻¹) • (weilAltCLM (ι := ι) (E := E) (F := F))
      ).contDiff.comp hf
    simpa only [Function.comp_def, smul_apply, weilAltCLM_on] using this

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem contDiff_compCLM {form : D → F [⋀^ι]→L[ℝ] G} {linear : D → E →L[ℝ] F}
    (hform : ContDiff ℝ r form) (hlinear : ContDiff ℝ r linear) :
    ContDiff ℝ r (fun x => (form x).compContinuousLinearMap (linear x)) := by
  apply contDiff_alt_iff.mpr
  exact ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : ι => E) (fun _ : ι => F) G).contDiff.comp
      (contDiff_pi.mpr fun _ => hlinear)).clm_apply
    (contDiff_alt_iff.mp hform)

end CompCLM

section Param

variable {P U E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure U} [IsLocallyFiniteMeasure μ]

theorem contDiffOn_integral_param {n : ℕ∞} {F : P → U → E} {s : Set P} {k : Set U}
    (hs : IsOpen s) (hk : IsCompact k) (hFk : ∀ p ∈ s, ∀ u ∉ k, F p u = 0)
    (hF : ContDiffOn ℝ n (uncurry F) (s ×ˢ univ)) :
    ContDiffOn ℝ n (fun p => ∫ u, F p u ∂μ) s := by
  let g : P → U → E := fun p x => F p (-x)
  have hgs : ∀ p, ∀ x, p ∈ s → x ∉ -k → g p x = 0 := by
    intro p x hp hx
    exact hFk p hp (-x) (by simpa using hx)
  have hg : ContDiffOn ℝ n (uncurry g) (s ×ˢ univ) := by
    have : uncurry g = uncurry F ∘ fun q : P × U => (q.1, -q.2) := by
      ext q; rfl
    rw [this]
    refine hF.comp (by fun_prop) ?_
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have H := contDiffOn_convolution_right_with_param_comp (μ := μ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (v := fun _ : P => (0 : U)) contDiffOn_const hs hk.neg hgs
    (locallyIntegrable_const (1 : ℝ)) hg
  refine H.congr ?_
  intro p _
  simp [convolution, g]

theorem contDiff_integral_param {n : ℕ∞} {F : P → U → E}
    (hF : ContDiff ℝ n (uncurry F))
    (hloc : ∀ p₀ : P, ∃ s ∈ 𝓝 p₀, ∃ k : Set U, IsCompact k ∧ ∀ p ∈ s, ∀ u ∉ k, F p u = 0) :
    ContDiff ℝ n (fun p => ∫ u, F p u ∂μ) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  obtain ⟨s, hs, k, hk, hFk⟩ := hloc p₀
  obtain ⟨t, hts, ht, hp₀⟩ := mem_nhds_iff.1 hs
  have := contDiffOn_integral_param (μ := μ) ht hk (fun p hp u hu => hFk p (hts hp) u hu)
    hF.contDiffOn
  exact this.contDiffAt (ht.mem_nhds hp₀)

omit [MeasurableSpace U] [BorelSpace U] in
theorem fderiv_partial_eq {n : WithTop ℕ∞} {F : P → U → E} (hF : ContDiff ℝ n (uncurry F))
    (hn : n ≠ 0) (p : P) (u : U) :
    HasFDerivAt (fun p => F p u)
      ((fderiv ℝ (uncurry F) (p, u)).comp (ContinuousLinearMap.inl ℝ P U)) p := by
  have h1 : HasFDerivAt (fun p : P => (p, u)) (ContinuousLinearMap.inl ℝ P U) p :=
    hasFDerivAt_prodMk_left p u
  exact ((hF.differentiable hn (p, u)).hasFDerivAt).comp p h1

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ U]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ P] in
theorem integrable_of_compact {f : U → E} (hf : Continuous f) {k : Set U} (hk : IsCompact k)
    (hfk : ∀ u ∉ k, f u = 0) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hk hfk)

theorem hasFDerivAt_integral_param {F : P → U → E} {n : WithTop ℕ∞}
    (hF : ContDiff ℝ n (uncurry F)) (hn : 1 ≤ n) {p₀ : P} {s : Set P} (hs : s ∈ 𝓝 p₀)
    {k : Set U} (hk : IsCompact k) (hFk : ∀ p ∈ s, ∀ u ∉ k, F p u = 0) :
    HasFDerivAt (fun p => ∫ u, F p u ∂μ) (∫ u, fderiv ℝ (fun p => F p u) p₀ ∂μ) p₀ := by
  have hn0 : n ≠ 0 := by
    intro h; rw [h] at hn; exact absurd hn (by simp)
  have hFc : Continuous (uncurry F) := hF.continuous
  have hD : ∀ p u, fderiv ℝ (fun p => F p u) p =
      (fderiv ℝ (uncurry F) (p, u)).comp (ContinuousLinearMap.inl ℝ P U) :=
    fun p u => (fderiv_partial_eq hF hn0 p u).fderiv
  have hDc : Continuous fun q : P × U => fderiv ℝ (fun p => F p q.2) q.1 := by
    simp_rw [hD]
    exact ((hF.continuous_fderiv hn0).comp (by fun_prop : Continuous fun q : P × U => (q.1, q.2))
      ).clm_comp continuous_const
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
  have hcomp : IsCompact (Metric.closedBall p₀ (r / 2) ×ˢ k) :=
    (isCompact_closedBall p₀ (r / 2)).prod hk
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hDc.continuousOn
  have hball : Metric.ball p₀ (r / 2) ⊆ s := fun p hp =>
    hrs (Metric.ball_subset_ball (by linarith) hp)
  have hzero : ∀ p ∈ Metric.ball p₀ (r / 2), ∀ u ∉ k, fderiv ℝ (fun p => F p u) p = 0 := by
    intro p hp u hu
    have hev : (fun p => F p u) =ᶠ[𝓝 p] fun _ => 0 := by
      have : Metric.ball p₀ r ∈ 𝓝 p :=
        Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hp)
      filter_upwards [this] with q hq
      exact hFk q (hrs hq) u hu
    rw [hev.fderiv_eq]
    simp
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F' := fun p u => fderiv ℝ (fun p => F p u) p) (bound := k.indicator fun _ => M)
    (Metric.ball_mem_nhds p₀ (by linarith : 0 < r / 2)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun p =>
      (hFc.comp (by fun_prop : Continuous fun u : U => (p, u))).aestronglyMeasurable
  · exact integrable_of_compact (hFc.comp (by fun_prop : Continuous fun u : U => (p₀, u))) hk
      (fun u hu => hFk p₀ (mem_of_mem_nhds hs) u hu)
  · exact (hDc.comp (by fun_prop : Continuous fun u : U => (p₀, u))).aestronglyMeasurable
  · refine Eventually.of_forall fun u p hp => ?_
    by_cases hu : u ∈ k
    · rw [indicator_of_mem hu]
      exact hM (p, u) ⟨Metric.ball_subset_closedBall hp, hu⟩
    · rw [hzero p hp u hu, indicator_of_notMem hu]
      simp
  · exact (integrableOn_const (hk.measure_lt_top.ne)).integrable_indicator hk.measurableSet
  · exact Eventually.of_forall fun u p _ =>
      (fderiv_partial_eq hF hn0 p u).congr_fderiv (hD p u).symm

omit [FiniteDimensional ℝ P] in
theorem integrable_fderiv_param {F : P → U → E} {n : WithTop ℕ∞}
    (hF : ContDiff ℝ n (uncurry F)) (hn : 1 ≤ n) {p₀ : P} {s : Set P} (hs : s ∈ 𝓝 p₀)
    {k : Set U} (hk : IsCompact k) (hFk : ∀ p ∈ s, ∀ u ∉ k, F p u = 0) :
    Integrable (fun u => fderiv ℝ (fun p => F p u) p₀) μ := by
  have hn0 : n ≠ 0 := by
    intro h; rw [h] at hn; exact absurd hn (by simp)
  have hD : ∀ p u, fderiv ℝ (fun p => F p u) p =
      (fderiv ℝ (uncurry F) (p, u)).comp (ContinuousLinearMap.inl ℝ P U) :=
    fun p u => (fderiv_partial_eq hF hn0 p u).fderiv
  have hDc : Continuous fun q : P × U => fderiv ℝ (fun p => F p q.2) q.1 := by
    simp_rw [hD]
    exact ((hF.continuous_fderiv hn0).comp (by fun_prop : Continuous fun q : P × U => (q.1, q.2))
      ).clm_comp continuous_const
  refine integrable_of_compact (hDc.comp (by fun_prop : Continuous fun u : U => (p₀, u))) hk ?_
  intro u hu
  have hev : (fun p => F p u) =ᶠ[𝓝 p₀] fun _ => 0 := by
    filter_upwards [hs] with q hq
    exact hFk q hq u hu
  show fderiv ℝ (fun p => F p u) p₀ = 0
  rw [hev.fderiv_eq]
  simp

end Param

end Bost.Lafforgue
