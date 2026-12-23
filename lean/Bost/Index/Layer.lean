module

public import Bost.LocallyCompact.VectorKernelMetric
public import Bost.LocallyCompact.VectorKernelSeries
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.MeasureTheory.VectorMeasure.Prod

@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.VectorMeasure
open ContinuousLinearMap (lsmul)
open scoped NNReal ENNReal Topology

namespace Bost.Index

open Bost.LocallyCompact.VectorKernelSampling

variable {Ω Z D : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

def layer (Λ : VectorMeasure Z D) (k : Ω × Z → ℝ) (read : Ω × Z → Ω) (y : Ω) : VectorMeasure Ω D :=
  (Λ.withDensity (fun z => k (y, z)) (lsmul ℝ ℝ)).map fun z => read (y, z)

section Layer

variable {Λ : VectorMeasure Z D} {k k' : Ω × Z → ℝ} {read : Ω × Z → Ω}

omit [CompleteSpace D] in
theorem layer_apply (hr : Measurable read) {y : Ω} (hk : Λ.Integrable fun z => k (y, z))
    {A : Set Ω} (hA : MeasurableSet A) :
    layer Λ k read y A =
      ∫ᵛ z, ((fun z => read (y, z)) ⁻¹' A).indicator (fun z => k (y, z)) z ∂[lsmul ℝ ℝ; Λ] := by
  have hm : Measurable fun z => read (y, z) := hr.comp measurable_prodMk_left
  rw [layer, map_apply _ hm hA, VectorMeasure.withDensity_apply hk, VectorMeasure.integral_indicator (hm hA)]

omit [CompleteSpace D] in
theorem layer_of_not_integrable {y : Ω} (hk : ¬Λ.Integrable fun z => k (y, z)) :
    layer Λ k read y = 0 := by
  simp [layer, VectorMeasure.withDensity, hk]

omit [CompleteSpace D] in
theorem variation_layer_set_le (hr : Measurable read) (y : Ω) {A : Set Ω} (hA : MeasurableSet A) :
    (layer Λ k read y).variation A ≤
      ∫⁻ z in (fun z => read (y, z)) ⁻¹' A, ‖k (y, z)‖ₑ ∂Λ.variation := by
  have hm : Measurable fun z => read (y, z) := hr.comp measurable_prodMk_left
  by_cases hk : Λ.Integrable fun z => k (y, z)
  · have h : (layer Λ k read y).variation ≤
        (Λ.variation.withDensity fun z => ‖k (y, z)‖ₑ).map fun z => read (y, z) := by
      refine variation_le_of_forall_enorm_le fun s hs => ?_
      rw [layer, map_apply _ hm hs, VectorMeasure.withDensity_apply hk, Measure.map_apply hm hs,
        MeasureTheory.withDensity_apply _ (hm hs)]
      refine enorm_setIntegral_le_lintegral_enorm.trans ?_
      calc _ ≤ 1 * ∫⁻ z in (fun z => read (y, z)) ⁻¹' s, ‖k (y, z)‖ₑ ∂Λ.variation :=
            mul_le_mul_left (ContinuousLinearMap.opENorm_lsmul_le (𝕜 := ℝ) (R := ℝ) (E := D)) _
        _ = _ := one_mul _
    refine (h A).trans_eq ?_
    rw [Measure.map_apply hm hA, MeasureTheory.withDensity_apply _ (hm hA)]
  · rw [layer_of_not_integrable hk, variation_zero]
    exact zero_le

omit [CompleteSpace D] in
theorem variation_layer_le (hr : Measurable read) (y : Ω) :
    (layer Λ k read y).variation univ ≤ ∫⁻ z, ‖k (y, z)‖ₑ ∂Λ.variation := by
  refine (variation_layer_set_le hr y MeasurableSet.univ).trans_eq ?_
  rw [preimage_univ, Measure.restrict_univ]

omit [CompleteSpace D] in
theorem stronglyMeasurable_layer [SFinite Λ.variation] (hr : Measurable read) (hk : Measurable k)
    (hint : ∀ y, Λ.Integrable fun z => k (y, z)) {A : Set Ω} (hA : MeasurableSet A) :
    StronglyMeasurable fun y => layer Λ k read y A := by
  have he : (fun y => layer Λ k read y A) = fun y =>
      ∫ᵛ z, (read ⁻¹' A).indicator k (y, z) ∂[lsmul ℝ ℝ; Λ] := by
    funext y
    rw [layer_apply hr (hint y) hA]
    rfl
  rw [he]
  exact StronglyMeasurable.integral_vectorMeasure_prod_right'
    (hk.indicator (hr hA)).stronglyMeasurable

omit [CompleteSpace D] in
theorem layer_eq_zero (hr : Measurable read) (y : Ω) {A : Set Ω}
    (h : ∀ z, read (y, z) ∈ A → k (y, z) = 0) : layer Λ k read y A = 0 := by
  by_cases hA : MeasurableSet A
  · by_cases hk : Λ.Integrable fun z => k (y, z)
    · rw [layer_apply hr hk hA]
      have hz : ((fun z => read (y, z)) ⁻¹' A).indicator (fun z => k (y, z)) = fun _ => 0 := by
        funext z
        by_cases hz : read (y, z) ∈ A
        · rw [indicator_of_mem (show z ∈ (fun z => read (y, z)) ⁻¹' A from hz), h z hz]
        · rw [indicator_of_notMem (show z ∉ (fun z => read (y, z)) ⁻¹' A from hz)]
      rw [hz]
      exact integral_zero
    · rw [layer_of_not_integrable hk]
      rfl
  · exact VectorMeasure.not_measurable _ hA

omit [CompleteSpace D] in
theorem layer_sub (hr : Measurable read) {y : Ω} (hk : Λ.Integrable fun z => k (y, z))
    (hk' : Λ.Integrable fun z => k' (y, z)) :
    layer Λ k read y - layer Λ k' read y = layer Λ (k - k') read y := by
  have hm : Measurable fun z => read (y, z) := hr.comp measurable_prodMk_left
  have hkk : Λ.Integrable fun z => (k - k') (y, z) := hk.sub hk'
  refine VectorMeasure.ext fun A hA => ?_
  have hi : ((fun z => read (y, z)) ⁻¹' A).indicator (fun z => (k - k') (y, z)) =
      ((fun z => read (y, z)) ⁻¹' A).indicator (fun z => k (y, z)) -
        ((fun z => read (y, z)) ⁻¹' A).indicator (fun z => k' (y, z)) :=
    indicator_sub' _ _ _
  rw [sub_apply, layer_apply hr hk hA, layer_apply hr hk' hA, layer_apply hr hkk hA, hi,
    VectorMeasure.integral_sub ((VectorMeasure.Integrable.integrableOn hk).integrable_indicator (hm hA))
      ((VectorMeasure.Integrable.integrableOn hk').integrable_indicator (hm hA))]

omit [CompleteSpace D] in
theorem variation_layer_sub_le (hr : Measurable read) {y : Ω}
    (hk : Λ.Integrable fun z => k (y, z)) (hk' : Λ.Integrable fun z => k' (y, z)) :
    (layer Λ k read y - layer Λ k' read y).variation univ ≤
      ∫⁻ z, ‖k (y, z) - k' (y, z)‖ₑ ∂Λ.variation := by
  rw [layer_sub hr hk hk']
  exact variation_layer_le hr y

end Layer

section Param

variable {T : Type*} [TopologicalSpace T] {Λ : VectorMeasure Z D} {read : Ω × Z → Ω}

omit [CompleteSpace D] in
omit [TopologicalSpace T] in
theorem tendsto_variation_layer_sub {l : Filter T} [l.IsCountablyGenerated] {k : T → Ω × Z → ℝ}
    {t₀ : T} (hr : Measurable read) (hk : ∀ t, Measurable (k t)) (y : Ω) (g : Z → ℝ≥0∞)
    (hg : ∫⁻ z, g z ∂Λ.variation ≠ ∞) (hb : ∀ t z, ‖k t (y, z)‖ₑ ≤ g z)
    (hlim : ∀ z, Tendsto (fun t => k t (y, z)) l (𝓝 (k t₀ (y, z)))) :
    Tendsto (fun t => (layer Λ (k t) read y - layer Λ (k t₀) read y).variation univ) l (𝓝 0) := by
  have hint : ∀ t, Λ.Integrable fun z => k t (y, z) := fun t =>
    ⟨((hk t).comp measurable_prodMk_left).aestronglyMeasurable,
      (lintegral_mono fun z => hb t z).trans_lt hg.lt_top⟩
  have hI : Tendsto (fun t => ∫⁻ z, ‖k t (y, z) - k t₀ (y, z)‖ₑ ∂Λ.variation) l (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence (μ := Λ.variation) (l := l)
      (F := fun t z => ‖k t (y, z) - k t₀ (y, z)‖ₑ) (f := fun _ => 0) (fun z => 2 * g z)
      (Eventually.of_forall fun t => ((((hk t).comp measurable_prodMk_left).sub
        ((hk t₀).comp measurable_prodMk_left)).enorm))
      (Eventually.of_forall fun t => ae_of_all _ fun z =>
        (enorm_sub_le).trans (by rw [two_mul]; exact add_le_add (hb t z) (hb t₀ z)))
      (by rw [lintegral_const_mul' _ _ (by norm_num)]; exact ENNReal.mul_ne_top (by norm_num) hg)
      (ae_of_all _ fun z => by
        have := ((hlim z).sub_const (k t₀ (y, z))).enorm
        simpa only [sub_self, enorm_zero] using this)
    simpa only [lintegral_zero] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hI (fun _ => zero_le)
    fun t => variation_layer_sub_le hr (hint t) (hint t₀)

end Param

section Series

variable {T : Type*} [TopologicalSpace T]

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem norm_apply_le_of_variation {μ : VectorMeasure Ω D} {c : ℝ} (hc : 0 ≤ c)
    (h : μ.variation univ ≤ ENNReal.ofReal c) (E : Set Ω) : ‖μ E‖ ≤ c := by
  have : IsFiniteMeasure μ.variation := ⟨(h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine (norm_measure_le_variation (μ := μ)).trans ?_
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono (subset_univ E)).trans h)
  rwa [ENNReal.toReal_ofReal hc] at h2

def ofSeries (K : ℕ → Ω → VectorMeasure Ω D)
    (hK : ∀ i E, MeasurableSet E → StronglyMeasurable fun y => K i y E) (c : ℕ → Ω → ℝ)
    (hc0 : ∀ i y, 0 ≤ c i y) (hc : ∀ i y, (K i y).variation univ ≤ ENNReal.ofReal (c i y))
    (hs : ∀ y, Summable fun i => c i y) {M : ℝ≥0} (hM : ∀ y, ∑' i, c i y ≤ M) :
    BoundedRows Ω D M where
  rows y := rowSeries (fun i => K i y) (fun i => c i y) (fun i => hc0 i y) (fun i => hc i y) (hs y)
  mass y := (variation_rowSeries_le _ _ _ _ _).trans
    ((ENNReal.ofReal_le_ofReal (hM y)).trans_eq ENNReal.ofReal_coe_nnreal)
  measurable_eval E hE := by
    simp only [rowSeries_apply]
    apply stronglyMeasurable_of_tendsto (atTop : Filter (Finset ℕ))
      (f := fun n : Finset ℕ => fun y => ∑ i ∈ n, K i y E)
    · intro n
      exact Finset.stronglyMeasurable_fun_sum n (fun i _ => hK i E hE)
    · exact tendsto_pi_nhds.mpr fun y =>
        ((hs y).of_norm_bounded fun i => norm_apply_le_of_variation (hc0 i y) (hc i y) E).hasSum

omit [NormedAlgebra ℝ D] in
theorem ofSeries_rows (K : ℕ → Ω → VectorMeasure Ω D)
    (hK : ∀ i E, MeasurableSet E → StronglyMeasurable fun y => K i y E) (c : ℕ → Ω → ℝ)
    (hc0 : ∀ i y, 0 ≤ c i y) (hc : ∀ i y, (K i y).variation univ ≤ ENNReal.ofReal (c i y))
    (hs : ∀ y, Summable fun i => c i y) {M : ℝ≥0} (hM : ∀ y, ∑' i, c i y ≤ M) (y : Ω) (E : Set Ω) :
    (ofSeries K hK c hc0 hc hs hM).rows y E = ∑' i, K i y E := rfl

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem variation_finsetSum_le {ι : Type*} (s : Finset ι) (μ : ι → VectorMeasure Ω D) :
    (∑ j ∈ s, μ j).variation univ ≤ ∑ j ∈ s, (μ j).variation univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (Measure.le_iff'.mp (variation_add_le (μ := μ a) (ν := ∑ j ∈ s, μ j)) univ).trans ?_
    rw [Measure.add_apply]
    exact add_le_add le_rfl ih

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
omit [TopologicalSpace T] in
theorem tendsto_variation_finsetSum {ι : Type*} (s : Finset ι) {l : Filter T}
    (K : T → ι → VectorMeasure Ω D) (t₀ : T)
    (hK : ∀ j ∈ s, Tendsto (fun t => (K t j - K t₀ j).variation univ) l (𝓝 0)) :
    Tendsto (fun t => ((∑ j ∈ s, K t j) - ∑ j ∈ s, K t₀ j).variation univ) l (𝓝 0) := by
  have hsum : Tendsto (fun t => ∑ j ∈ s, (K t j - K t₀ j).variation univ) l (𝓝 0) := by
    have := tendsto_finsetSum s hK
    simpa only [Finset.sum_const_zero] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun t => ?_
  rw [← Finset.sum_sub_distrib]
  exact variation_finsetSum_le s _

omit [NormedAlgebra ℝ D] in
omit [TopologicalSpace T] in
theorem tendsto_variation_tsum {l : Filter T} (μ : T → VectorMeasure Ω D)
    (K : T → ℕ → VectorMeasure Ω D) (hμ : ∀ t E, μ t E = ∑' i, K t i E) (b : ℕ → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hKb : ∀ t i, (K t i).variation univ ≤ ENNReal.ofReal (b i)) (hb : Summable b) (t₀ : T)
    (hK : ∀ i, Tendsto (fun t => (K t i - K t₀ i).variation univ) l (𝓝 0)) :
    Tendsto (fun t => (μ t - μ t₀).variation univ) l (𝓝 0) := by
  let c : T → ℕ → ℝ := fun t i => ((K t i - K t₀ i).variation univ).toReal
  have hc0 : ∀ t i, 0 ≤ c t i := fun t i => ENNReal.toReal_nonneg
  have hsub : ∀ t i, (K t i - K t₀ i).variation univ ≤ ENNReal.ofReal (2 * b i) := fun t i => by
    refine (Measure.le_iff'.mp (variation_sub_le (μ := K t i) (ν := K t₀ i)) univ).trans ?_
    rw [Measure.add_apply, two_mul, ENNReal.ofReal_add (hb0 i) (hb0 i)]
    exact add_le_add (hKb t i) (hKb t₀ i)
  have hcb : ∀ t i, c t i ≤ 2 * b i := fun t i => by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsub t i)
    rwa [ENNReal.toReal_ofReal (by linarith [hb0 i])] at h
  have hcs : ∀ t, Summable (c t) := fun t =>
    Summable.of_nonneg_of_le (hc0 t) (hcb t) (hb.mul_left 2)
  have hvc : ∀ t i, (K t i - K t₀ i).variation univ ≤ ENNReal.ofReal (c t i) := fun t i => by
    rw [ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsub t i)
  have hs : ∀ t E, Summable fun i => K t i E := fun t E =>
    hb.of_norm_bounded fun i => norm_apply_le_of_variation (hb0 i) (hKb t i) E
  have heq : ∀ t, μ t - μ t₀ =
      rowSeries (fun i => K t i - K t₀ i) (c t) (hc0 t) (hvc t) (hcs t) := by
    intro t
    ext A hA
    rw [sub_apply, hμ, hμ, rowSeries_apply, ← (hs t A).tsum_sub (hs t₀ A)]
    rfl
  have hlim : Tendsto (fun t => ∑' i, c t i) l (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := l) (f := c) (g := fun _ => 0)
      (bound := fun i => 2 * b i) (hb.mul_left 2)
      (fun i => by
        have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hK i)
        rw [ENNReal.toReal_zero] at this
        exact this)
      (Eventually.of_forall fun t i => by
        rw [Real.norm_of_nonneg (hc0 t i)]
        exact hcb t i)
    simpa only [tsum_zero] using h
  have hup : ∀ t, (μ t - μ t₀).variation univ ≤ ENNReal.ofReal (∑' i, c t i) := fun t => by
    rw [heq t]
    exact variation_rowSeries_le _ _ _ _ _
  have hlim' : Tendsto (fun t => ENNReal.ofReal (∑' i, c t i)) l (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun _ => zero_le) hup

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem continuous_toFiniteVariation {M : ℝ≥0} (K : T → BoundedRows Ω D M) (y : Ω)
    (h : ∀ t₀, Tendsto (fun t => ((K t).rows y - (K t₀).rows y).variation univ) (𝓝 t₀) (𝓝 0)) :
    Continuous fun t => (K t).toFiniteVariation y :=
  continuous_iff_continuousAt.mpr fun t₀ => FiniteVariationRow.tendsto_of_variation_zero (h t₀)

end Series

section Represent

variable {X E V : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem ae_smul_eq_of_withDensity {ν : Measure X} {F : X → V} (hF : AEStronglyMeasurable F ν)
    {g g' : X → ℝ} (h : g =ᵐ[ν.withDensity fun x => ‖F x‖ₑ] g') :
    (fun x => g x • F x) =ᵐ[ν] fun x => g' x • F x := by
  have h' := (ae_withDensity_iff' hF.enorm).mp h
  filter_upwards [h'] with x hx
  by_cases h0 : ‖F x‖ₑ = 0
  · rw [enorm_eq_zero.mp h0, smul_zero, smul_zero]
  · rw [hx h0]

omit [CompleteSpace V] in
theorem integrable_smul_of_withDensity {ν : Measure X} {F : X → V} (hF : AEStronglyMeasurable F ν)
    {g : X → ℝ} (hg : Integrable g (ν.withDensity fun x => ‖F x‖ₑ)) :
    Integrable (fun x => g x • F x) ν := by
  have he := ae_smul_eq_of_withDensity hF hg.1.ae_eq_mk
  refine Integrable.congr ⟨hg.1.stronglyMeasurable_mk.aestronglyMeasurable.smul hF, ?_⟩ he.symm
  have h1 : ∫⁻ x, ‖hg.1.mk g x • F x‖ₑ ∂ν =
      ∫⁻ x, ‖hg.1.mk g x‖ₑ ∂(ν.withDensity fun x => ‖F x‖ₑ) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hF.enorm
      hg.1.stronglyMeasurable_mk.enorm.aemeasurable]
    exact lintegral_congr fun x => by simp only [enorm_smul, Pi.mul_apply, mul_comm]
  have h2 : ∫⁻ x, ‖hg.1.mk g x‖ₑ ∂(ν.withDensity fun x => ‖F x‖ₑ) =
      ∫⁻ x, ‖g x‖ₑ ∂(ν.withDensity fun x => ‖F x‖ₑ) :=
    lintegral_congr_ae (hg.1.ae_eq_mk.symm.fun_comp _)
  show ∫⁻ x, ‖hg.1.mk g x • F x‖ₑ ∂ν < ∞
  rw [h1, h2]
  exact hg.2

omit [CompleteSpace V] in
theorem apply_integral_eq (Λ : VectorMeasure X E) [IsFiniteMeasure Λ.variation] (L : E →L[ℝ] V)
    {ν : Measure X} {F : X → V} (hF : AEStronglyMeasurable F ν)
    (hΛ : ∀ C, MeasurableSet C → L (Λ C) = ∫ x in C, F x ∂ν) {g : X → ℝ}
    (hg : Integrable g (Λ.variation + ν.withDensity fun x => ‖F x‖ₑ)) :
    L (∫ᵛ x, g x ∂[lsmul ℝ ℝ; Λ]) = ∫ x, g x • F x ∂ν := by
  set ρ := Λ.variation + ν.withDensity fun x => ‖F x‖ₑ with hρ
  have h1 : Λ.variation ≤ ρ := Measure.le_add_right le_rfl
  have h2 : ν.withDensity (fun x => ‖F x‖ₑ) ≤ ρ := Measure.le_add_left le_rfl
  have hd : ∀ f f₀ : X →₁[ρ] ℝ, ∫⁻ x, ‖f x - f₀ x‖ₑ ∂ρ = edist f f₀ := fun f f₀ => by
    rw [L1.edist_def]
    exact lintegral_congr fun x => (edist_eq_enorm_sub _ _).symm
  have hlim : ∀ f₀ : X →₁[ρ] ℝ, Tendsto (fun f : X →₁[ρ] ℝ => edist f f₀) (𝓝 f₀) (𝓝 0) := fun f₀ => by
    have := (tendsto_id (x := 𝓝 f₀)).edist (tendsto_const_nhds (x := f₀))
    simpa only [edist_self, id_eq] using this
  refine Integrable.induction (μ := ρ)
    (fun g => L (∫ᵛ x, g x ∂[lsmul ℝ ℝ; Λ]) = ∫ x, g x • F x ∂ν) ?_ ?_ ?_ ?_ hg
  · intro c s hs _
    have he : (fun x => s.indicator (fun _ => c) x • F x) = s.indicator (fun x => c • F x) := by
      funext x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_smul]
    rw [VectorMeasure.integral_indicator_const _ hs, ContinuousLinearMap.lsmul_apply, _root_.map_smul,
      hΛ s hs, he, MeasureTheory.integral_indicator hs, MeasureTheory.integral_smul]
  · intro f g _ hf hg hPf hPg
    have e1 : (fun x => (f + g) x • F x) = fun x => f x • F x + g x • F x := by
      funext x
      rw [Pi.add_apply, add_smul]
    rw [VectorMeasure.integral_add (hf.mono_measure h1) (hg.mono_measure h1), _root_.map_add, hPf, hPg, e1,
      integral_add (integrable_smul_of_withDensity hF (hf.mono_measure h2))
        (integrable_smul_of_withDensity hF (hg.mono_measure h2))]
  · apply isClosed_eq
    · refine L.continuous.comp (continuous_iff_continuousAt.mpr fun f₀ => ?_)
      refine VectorMeasure.tendsto_integral_of_L1 _ ((Lp.aestronglyMeasurable f₀).mono_measure h1)
        (Eventually.of_forall fun f => (L1.integrable_coeFn f).mono_measure h1) ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim f₀)
        (fun _ => zero_le) fun f => ?_
      rw [← hd]
      exact lintegral_mono' h1 le_rfl
    · refine continuous_iff_continuousAt.mpr fun f₀ => ?_
      refine MeasureTheory.tendsto_integral_of_L1 _
        (integrable_smul_of_withDensity hF ((L1.integrable_coeFn f₀).mono_measure h2)).1
        (Eventually.of_forall fun f =>
          integrable_smul_of_withDensity hF ((L1.integrable_coeFn f).mono_measure h2)) ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim f₀)
        (fun _ => zero_le) fun f => ?_
      rw [← hd]
      calc ∫⁻ x, ‖f x • F x - f₀ x • F x‖ₑ ∂ν
          = ∫⁻ x, ‖f x - f₀ x‖ₑ ∂(ν.withDensity fun x => ‖F x‖ₑ) := by
            rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ ν hF.enorm
              (Eventually.of_forall fun _ => enorm_lt_top)]
            exact lintegral_congr fun x => by
              simp only [← sub_smul, enorm_smul, Pi.mul_apply, mul_comm]
        _ ≤ ∫⁻ x, ‖f x - f₀ x‖ₑ ∂ρ := lintegral_mono' h2 le_rfl
  · intro f g hfg _ hPf
    rw [← VectorMeasure.integral_congr_ae (ae_mono h1 hfg), hPf]
    exact integral_congr_ae (ae_smul_eq_of_withDensity hF (ae_mono h2 hfg))

end Represent

namespace BoundedRows

def mono {M M' : ℝ≥0} (K : BoundedRows Ω D M) (h : M ≤ M') : BoundedRows Ω D M' where
  rows := K.rows
  mass y := (K.mass y).trans (ENNReal.coe_le_coe.mpr h)
  measurable_eval := K.measurable_eval

end BoundedRows

end Bost.Index
