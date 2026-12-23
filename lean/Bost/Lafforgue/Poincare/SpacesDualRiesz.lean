module

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Bost.Lafforgue

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

private theorem riesz_tendsto_toLp [Fact (1 ≤ p)] (hp : p ≠ ∞) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → α → ℂ} {f G : α → ℂ} (hF : ∀ i, MemLp (F i) p μ)
    (hf : MemLp f p μ) (hG : MemLp G p μ) (hb : ∀ i x, ‖F i x‖ ≤ ‖G x‖)
    (hl : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => (hF i).toLp (F i)) l (𝓝 (hf.toLp f)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have hfG : ∀ x, ‖f x‖ ≤ ‖G x‖ := fun x =>
    le_of_tendsto (hl x).norm (Eventually.of_forall fun i => hb i x)
  have hlim : Tendsto (fun i => ∫⁻ x, ‖F i x - f x‖ₑ ^ p.toReal ∂μ) l (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence' (μ := μ) (l := l)
      (F := fun i x => ‖F i x - f x‖ₑ ^ p.toReal) (f := fun _ => 0)
      (fun x => (2 * ‖G x‖ₑ) ^ p.toReal)
      (Eventually.of_forall fun i => ((hF i).aestronglyMeasurable.sub hf.aestronglyMeasurable).enorm.pow_const _)
      (Eventually.of_forall fun i => Eventually.of_forall fun x => by
        refine ENNReal.rpow_le_rpow ?_ hP.le
        calc ‖F i x - f x‖ₑ = ENNReal.ofReal ‖F i x - f x‖ := (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal (2 * ‖G x‖) := ENNReal.ofReal_le_ofReal
            (by linarith [norm_sub_le (F i x) (f x), hb i x, hfG x])
          _ = 2 * ‖G x‖ₑ := by rw [ENNReal.ofReal_mul (by norm_num), ofReal_norm]; simp)
      ?_ ?_
    · simpa using this
    · simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hP.le (by simp)).ne]
      exact ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hP.le (by simp)).ne
        (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp hG).ne
    · refine Eventually.of_forall fun x => ?_
      have h1 : Tendsto (fun i => F i x - f x) l (𝓝 0) := by
        simpa using (hl x).sub_const (f x)
      have h1' : Tendsto (fun i => ‖F i x - f x‖ₑ) l (𝓝 0) := by
        have h0 := (continuous_enorm.tendsto (0 : ℂ)).comp h1
        rw [enorm_zero] at h0
        exact h0
      have h2 := ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp h1'
      rw [ENNReal.zero_rpow_of_pos hP] at h2
      exact h2
  have h3 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h3
  refine h3.congr fun i => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp ((hF i).aestronglyMeasurable.sub hf.aestronglyMeasurable)]
  rfl

private theorem riesz_exists_rn [SigmaFinite μ] (c : ComplexMeasure α)
    (hc : c ≪ᵥ μ.toENNRealVectorMeasure) :
    ∃ h : α → ℂ, Measurable h ∧ Integrable h μ ∧
      ∀ A, MeasurableSet A → c A = ∫ x in A, h x ∂μ := by
  have hi := ComplexMeasure.integrable_rnDeriv c μ
  obtain ⟨hre, him⟩ := (ComplexMeasure.absolutelyContinuous_ennreal_iff c _).1 hc
  have e1 := SignedMeasure.withDensityᵥ_rnDeriv_eq _ μ hre
  have e2 := SignedMeasure.withDensityᵥ_rnDeriv_eq _ μ him
  refine ⟨hi.1.mk _, hi.1.stronglyMeasurable_mk.measurable, hi.congr hi.1.ae_eq_mk,
    fun A hA => ?_⟩
  rw [← integral_congr_ae (ae_restrict_of_ae hi.1.ae_eq_mk)]
  have k1 : (c A).re = ∫ x in A, (ComplexMeasure.rnDeriv c μ x).re ∂μ := by
    rw [show (c A).re = ComplexMeasure.re c A from rfl, ← e1,
      withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hA]
    rfl
  have k2 : (c A).im = ∫ x in A, (ComplexMeasure.rnDeriv c μ x).im ∂μ := by
    rw [show (c A).im = ComplexMeasure.im c A from rfl, ← e2,
      withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hA]
    rfl
  apply Complex.ext
  · rw [k1]
    exact integral_re hi.integrableOn
  · rw [k2]
    exact integral_im hi.integrableOn

private theorem riesz_exists_cmeasure [Fact (1 ≤ p)] (hp : p ≠ ∞) {U : α → ℂ}
    (hU : MemLp U p μ) (ℓ : Lp ℂ p μ →L[ℂ] ℂ) :
    ∃ c : ComplexMeasure α, c ≪ᵥ μ.toENNRealVectorMeasure ∧
      ∀ A (hA : MeasurableSet A), c A = ℓ ((hU.indicator hA.nullMeasurableSet).toLp (A.indicator U)) := by
  classical
  let T : Set α → Lp ℂ p μ := fun A =>
    if hA : MeasurableSet A then (hU.indicator hA.nullMeasurableSet).toLp (A.indicator U) else 0
  have hT : ∀ A (hA : MeasurableSet A), T A = (hU.indicator hA.nullMeasurableSet).toLp (A.indicator U) :=
    fun A hA => dite_eq_left hA
  have hTn : ∀ A, ¬MeasurableSet A → T A = 0 := fun A hA => dite_eq_right hA
  have hTnull : ∀ A, μ A = 0 → T A = 0 := by
    intro A hA0
    by_cases hA : MeasurableSet A
    · rw [hT A hA, Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [MemLp.coeFn_toLp (hU.indicator hA.nullMeasurableSet), measure_eq_zero_iff_ae_notMem.1 hA0]
        with x hx hxA
      rw [hx, Set.indicator_of_notMem hxA]
      rfl
    · exact hTn A hA
  have hadd : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      T (A ∪ B) = T A + T B := by
    intro A B hA hB hAB
    rw [hT _ (hA.union hB), hT _ hA, hT _ hB, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by
      simp [Set.indicator_union_of_disjoint hAB])
  have hsum : ∀ f : ℕ → Set α, (∀ i, MeasurableSet (f i)) → Pairwise (Function.onFun Disjoint f) →
      ∀ S : Finset ℕ, ∑ i ∈ S, T (f i) = T (⋃ i ∈ S, f i) := by
    intro f hf hd S
    induction S using Finset.induction_on with
    | empty => simp [hTnull ∅ measure_empty]
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, ih, Finset.set_biUnion_insert,
        hadd _ _ (hf j) (S.measurableSet_biUnion fun i _ => hf i)]
      exact Set.disjoint_iUnion₂_right.2 fun i hi => hd fun h => hj (h ▸ hi)
  refine ⟨{ measureOf' := fun A => ℓ (T A)
            empty' := by
              show ℓ (T ∅) = 0
              rw [hTnull ∅ measure_empty, map_zero]
            not_measurable' := fun A hA => by
              show ℓ (T A) = 0
              rw [hTn A hA, map_zero]
            m_iUnion' := fun f hf hd => ?_ }, ?_, fun A hA => by
              show ℓ (T A) = _
              rw [hT A hA]⟩
  · have hm : ∀ S : Finset ℕ, MemLp ((⋃ i ∈ S, f i).indicator U) p μ := fun S =>
      hU.indicator (S.measurableSet_biUnion fun i _ => hf i).nullMeasurableSet
    have key := riesz_tendsto_toLp hp hm (hU.indicator (MeasurableSet.iUnion hf).nullMeasurableSet) hU
      (fun S x => norm_indicator_le_norm_self _ _) (l := atTop) fun x => ?_
    · have H : HasSum (fun i => T (f i)) (T (⋃ i, f i)) := by
        show Tendsto _ atTop _
        rw [hT _ (MeasurableSet.iUnion hf)]
        refine key.congr fun S => ?_
        rw [hsum f hf hd S, hT _ (S.measurableSet_biUnion fun i _ => hf i)]
      exact ℓ.hasSum H
    · by_cases hx : x ∈ ⋃ i, f i
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
        rw [Set.indicator_of_mem hx]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop {j}] with S hS
        show U x = (⋃ i ∈ S, f i).indicator U x
        rw [Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨j, hS (Finset.mem_singleton_self j), hj⟩)]
      · rw [Set.indicator_of_notMem hx]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun S => ?_)
        show 0 = (⋃ i ∈ S, f i).indicator U x
        rw [Set.indicator_of_notMem fun h => hx (Set.iUnion₂_subset_iUnion _ _ h)]
  · intro A hA0
    by_cases hA : MeasurableSet A
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hA0
      show ℓ (T A) = 0
      rw [hTnull A hA0, map_zero]
    · show ℓ (T A) = 0
      rw [hTn A hA, map_zero]

private theorem riesz_memLp_mul_bdd {U s : α → ℂ} (hU : MemLp U p μ)
    (hs : AEStronglyMeasurable s μ) {C : ℝ} (hC : ∀ x, ‖s x‖ ≤ C) :
    MemLp (fun x => U x * s x) p μ :=
  hU.of_le_mul (hU.aestronglyMeasurable.mul hs) (Eventually.of_forall fun x => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

private theorem riesz_rep_simple [Fact (1 ≤ p)] {U h : α → ℂ} (hU : MemLp U p μ)
    (hh : Integrable h μ) (ℓ : Lp ℂ p μ →L[ℂ] ℂ)
    (hrep : ∀ A (hA : MeasurableSet A),
      ℓ ((hU.indicator hA.nullMeasurableSet).toLp (A.indicator U)) = ∫ x in A, h x ∂μ) :
    ∀ (σ : SimpleFunc α ℂ) (hm : MemLp (fun x => U x * σ x) p μ),
      ℓ (hm.toLp _) = ∫ x, h x * σ x ∂μ := by
  intro σ
  induction σ using SimpleFunc.induction with
  | @const c A hA =>
    intro hm
    have e2 : hm.toLp _ = c • (hU.indicator hA.nullMeasurableSet).toLp (A.indicator U) := by
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by
        by_cases hx : x ∈ A <;> simp [hx, mul_comm])
    have e3 : (fun x => h x * (SimpleFunc.piecewise A hA (SimpleFunc.const α c)
        (SimpleFunc.const α 0)) x) = A.indicator (fun x => h x * c) := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx]
    rw [e2, map_smul, hrep A hA, smul_eq_mul, e3, integral_indicator hA, integral_mul_const,
      mul_comm]
  | @add f g _ hf hg =>
    intro hm
    obtain ⟨Cf, hCf⟩ := f.exists_forall_norm_le
    obtain ⟨Cg, hCg⟩ := g.exists_forall_norm_le
    have mf := riesz_memLp_mul_bdd hU f.aestronglyMeasurable hCf
    have mg := riesz_memLp_mul_bdd hU g.aestronglyMeasurable hCg
    have e : hm.toLp _ = mf.toLp _ + mg.toLp _ := by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by simp [mul_add])
    rw [e, map_add, hf mf, hg mg,
      ← integral_add (hh.mul_bdd f.aestronglyMeasurable (Eventually.of_forall hCf))
        (hh.mul_bdd g.aestronglyMeasurable (Eventually.of_forall hCg))]
    congr 1
    ext x
    simp [mul_add]

private theorem riesz_rep_bdd [Fact (1 ≤ p)] (hp : p ≠ ∞) {U h : α → ℂ} (hU : MemLp U p μ)
    (hh : Integrable h μ) (ℓ : Lp ℂ p μ →L[ℂ] ℂ)
    (hrep : ∀ A (hA : MeasurableSet A),
      ℓ ((hU.indicator hA.nullMeasurableSet).toLp (A.indicator U)) = ∫ x in A, h x ∂μ) :
    ∀ s : α → ℂ, Measurable s → ∀ C : ℝ, 0 ≤ C → (∀ x, ‖s x‖ ≤ C) →
      ∀ hm : MemLp (fun x => U x * s x) p μ, ℓ (hm.toLp _) = ∫ x, h x * s x ∂μ := by
  intro s hs C hC0 hC hm
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) C := Metric.mem_closedBall_self hC0
  let σ : ℕ → SimpleFunc α ℂ := fun n => SimpleFunc.approxOn s hs (Metric.closedBall 0 C) 0 h0 n
  have hσK : ∀ n x, ‖σ n x‖ ≤ C := fun n x =>
    mem_closedBall_zero_iff.1 (SimpleFunc.approxOn_mem hs h0 n x)
  have hσt : ∀ x, Tendsto (fun n => σ n x) atTop (𝓝 (s x)) := fun x =>
    SimpleFunc.tendsto_approxOn hs h0 (subset_closure (mem_closedBall_zero_iff.2 (hC x)))
  have hm' : ∀ n, MemLp (fun x => U x * σ n x) p μ := fun n =>
    riesz_memLp_mul_bdd hU (σ n).aestronglyMeasurable (hσK n)
  have t1 : Tendsto (fun n => ℓ ((hm' n).toLp _)) atTop (𝓝 (ℓ (hm.toLp _))) :=
    (ℓ.continuous.tendsto _).comp (riesz_tendsto_toLp hp hm' hm (hU.const_mul (C : ℂ))
      (fun n x => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC0, mul_comm]
        exact mul_le_mul_of_nonneg_right (hσK n x) (norm_nonneg _))
      (fun x => (hσt x).const_mul (U x)))
  have t2 : Tendsto (fun n => ∫ x, h x * σ n x ∂μ) atTop (𝓝 (∫ x, h x * s x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖h x‖ * C)
      (fun n => hh.1.mul (σ n).aestronglyMeasurable) (hh.norm.mul_const C)
      (fun n => Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hσK n x) (norm_nonneg _))
      (Eventually.of_forall fun x => (hσt x).const_mul (h x))
  exact tendsto_nhds_unique (t1.congr fun n => riesz_rep_simple hU hh ℓ hrep (σ n) (hm' n)) t2

private theorem riesz_aux_le {a L P Q : ℝ} (hpq : P.HolderConjugate Q) (ha : 0 ≤ a)
    (hL : 0 ≤ L) (h : a ≤ L * a ^ (1 / P)) : a ≤ L ^ Q := by
  rcases ha.eq_or_lt with rfl | ha'
  · exact Real.rpow_nonneg hL _
  · have hsum : 1 / Q + 1 / P = 1 := by
      rw [one_div, one_div, add_comm]
      exact hpq.inv_add_inv_eq_one
    have e : a = a ^ (1 / Q) * a ^ (1 / P) := by
      rw [← Real.rpow_add ha', hsum, Real.rpow_one]
    have h1 : a ^ (1 / Q) ≤ L :=
      le_of_mul_le_mul_right (by rw [← e]; exact h) (Real.rpow_pos_of_pos ha' _)
    calc a = (a ^ (1 / Q)) ^ Q := by
          rw [← Real.rpow_mul ha, one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one]
      _ ≤ L ^ Q := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h1 hpq.symm.nonneg

private theorem riesz_memLp_dens [Fact (1 ≤ p)] (hp : p ≠ ∞) {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hpq : p.toReal.HolderConjugate q.toReal) {U h g : α → ℂ} (hU : MemLp U p μ)
    (hUm : Measurable U) (hU0 : ∀ x, U x ≠ 0) (hgm : Measurable g)
    (hhg : ∀ x, h x = U x * g x) (ℓ : Lp ℂ p μ →L[ℂ] ℂ)
    (hK : ∀ s : α → ℂ, Measurable s → ∀ C : ℝ, 0 ≤ C → (∀ x, ‖s x‖ ≤ C) →
      ∀ hm : MemLp (fun x => U x * s x) p μ, ℓ (hm.toLp _) = ∫ x, h x * s x ∂μ) :
    MemLp g q μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hP := hpq.pos
  have hQ := hpq.symm.pos
  have hPQ : (q.toReal - 1) * p.toReal = q.toReal := hpq.symm.sub_one_mul_conj
  have hq0 : q ≠ 0 := by
    intro h0
    simp [h0] at hQ
  let F : ℕ → Set α := fun n => {x | ‖g x‖ ^ (q.toReal - 1) ≤ n * ‖U x‖}
  have hFm : ∀ n, MeasurableSet (F n) := fun n =>
    measurableSet_le (hgm.norm.pow_const _) (measurable_const.mul hUm.norm)
  have hFmono : Monotone F := fun m n hmn x hx =>
    le_trans hx (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmn) (norm_nonneg _))
  have hFcov : ⋃ n, F n = univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (‖g x‖ ^ (q.toReal - 1) / ‖U x‖)
    exact ⟨n, (div_le_iff₀ (norm_pos_iff.2 (hU0 x))).1 hn⟩
  have hJ : ∀ n : ℕ, ∫⁻ x in F n, ‖g x‖ₑ ^ q.toReal ∂μ ≤ ENNReal.ofReal (‖ℓ‖ ^ q.toReal) := by
    intro n
    let s : α → ℂ := (F n).indicator fun x => ((‖g x‖ ^ q.toReal : ℝ) : ℂ) / g x / U x
    have hsm : Measurable s :=
      (((Complex.measurable_ofReal.comp (hgm.norm.pow_const _)).div hgm).div hUm).indicator
        (hFm n)
    have hsC : ∀ x, ‖s x‖ ≤ n := by
      intro x
      by_cases hx : x ∈ F n
      · simp only [s, Set.indicator_of_mem hx]
        by_cases hg0 : g x = 0
        · simp [hg0]
        · rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            ← Real.rpow_sub_one (norm_ne_zero_iff.2 hg0),
            div_le_iff₀ (norm_pos_iff.2 (hU0 x))]
          exact hx
      · simp [s, Set.indicator_of_notMem hx]
    have hm := riesz_memLp_mul_bdd hU hsm.aestronglyMeasurable hsC
    have hΦJ : ∫⁻ x, ‖U x * s x‖ₑ ^ p.toReal ∂μ = ∫⁻ x in F n, ‖g x‖ₑ ^ q.toReal ∂μ := by
      rw [← lintegral_indicator (hFm n)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ F n
      · simp only [s, Set.indicator_of_mem hx]
        rw [mul_div_cancel₀ _ (hU0 x)]
        by_cases hg0 : g x = 0
        · simp [hg0, ENNReal.zero_rpow_of_pos hP, ENNReal.zero_rpow_of_pos hQ]
        · rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP.le,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hQ.le, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), ← Real.rpow_sub_one (norm_ne_zero_iff.2 hg0),
            ← Real.rpow_mul (norm_nonneg _), hPQ]
      · simp [s, Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hP]
    have hJfin : ∫⁻ x in F n, ‖g x‖ₑ ^ q.toReal ∂μ ≠ ∞ := by
      rw [← hΦJ]
      exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp hm).ne
    have hhs : ∀ x, h x * s x = (F n).indicator (fun x => ((‖g x‖ ^ q.toReal : ℝ) : ℂ)) x := by
      intro x
      by_cases hx : x ∈ F n
      · simp only [s, Set.indicator_of_mem hx]
        rw [hhg x, mul_comm (U x), mul_assoc, mul_div_cancel₀ _ (hU0 x)]
        by_cases hg0 : g x = 0
        · simp [hg0, Real.zero_rpow hQ.ne']
        · exact mul_div_cancel₀ _ hg0
      · simp [s, Set.indicator_of_notMem hx]
    have hint : ∫ x, h x * s x ∂μ =
        (((∫⁻ x in F n, ‖g x‖ₑ ^ q.toReal ∂μ).toReal : ℝ) : ℂ) := by
      rw [integral_congr_ae (Eventually.of_forall hhs), integral_indicator (hFm n),
        integral_complex_ofReal]
      congr 1
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)
        (hgm.norm.pow_const _).aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hQ.le]
    have hnorm : ‖hm.toLp _‖ = ((∫⁻ x in F n, ‖g x‖ₑ ^ q.toReal ∂μ) ^ (1 / p.toReal)).toReal := by
      rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hm.aestronglyMeasurable, hΦJ]
    have hle := ℓ.le_opNorm (hm.toLp _)
    rw [hK s hsm n (Nat.cast_nonneg n) hsC hm, hint, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, hnorm, ← ENNReal.toReal_rpow] at hle
    rw [← ENNReal.ofReal_toReal hJfin]
    exact ENNReal.ofReal_le_ofReal (riesz_aux_le hpq ENNReal.toReal_nonneg (norm_nonneg _) hle)
  have hlin : ∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ ≤ ENNReal.ofReal (‖ℓ‖ ^ q.toReal) := by
    have t := tendsto_measure_iUnion_atTop (μ := μ.withDensity fun x => ‖g x‖ₑ ^ q.toReal) hFmono
    rw [hFcov, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at t
    refine le_of_tendsto' t fun n => ?_
    rw [Function.comp_apply, withDensity_apply _ (hFm n)]
    exact hJ n
  show eLpNorm g q μ < ∞
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq hgm.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin)

private theorem riesz_rep_all [Fact (1 ≤ p)] (hp : p ≠ ∞) {q : ℝ≥0∞} [p.HolderConjugate q]
    {U h g : α → ℂ} (hU : MemLp U p μ) (hUm : Measurable U) (hU0 : ∀ x, U x ≠ 0)
    (hgq : MemLp g q μ) (hhg : ∀ x, h x = U x * g x) (ℓ : Lp ℂ p μ →L[ℂ] ℂ)
    (hK : ∀ s : α → ℂ, Measurable s → ∀ C : ℝ, 0 ≤ C → (∀ x, ‖s x‖ ≤ C) →
      ∀ hm : MemLp (fun x => U x * s x) p μ, ℓ (hm.toLp _) = ∫ x, h x * s x ∂μ)
    (φ : Lp ℂ p μ) : ℓ φ = ∫ x, g x * φ x ∂μ := by
  have hφm := (Lp.stronglyMeasurable φ).measurable
  let G : ℕ → Set α := fun n => {x | ‖φ x‖ ≤ n * ‖U x‖}
  have hGm : ∀ n, MeasurableSet (G n) := fun n =>
    measurableSet_le hφm.norm (measurable_const.mul hUm.norm)
  let s : ℕ → α → ℂ := fun n => (G n).indicator fun x => φ x / U x
  have hsm : ∀ n, Measurable (s n) := fun n => (hφm.div hUm).indicator (hGm n)
  have hsC : ∀ n x, ‖s n x‖ ≤ n := by
    intro n x
    by_cases hx : x ∈ G n
    · simp only [s, Set.indicator_of_mem hx]
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hU0 x))]
      exact hx
    · simp [s, Set.indicator_of_notMem hx]
  have hm : ∀ n, MemLp (fun x => U x * s n x) p μ := fun n =>
    riesz_memLp_mul_bdd hU (hsm n).aestronglyMeasurable (hsC n)
  have hUs : ∀ n x, U x * s n x = (G n).indicator φ x := by
    intro n x
    by_cases hx : x ∈ G n
    · simp only [s, Set.indicator_of_mem hx]
      exact mul_div_cancel₀ _ (hU0 x)
    · simp [s, Set.indicator_of_notMem hx]
  have hev : ∀ x, ∀ᶠ n in atTop, x ∈ G n := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge (‖φ x‖ / ‖U x‖)
    filter_upwards [eventually_ge_atTop N] with n hn
    show ‖φ x‖ ≤ n * ‖U x‖
    rw [← div_le_iff₀ (norm_pos_iff.2 (hU0 x))]
    exact hN.trans (Nat.cast_le.2 hn)
  have t1 : Tendsto (fun n => ℓ ((hm n).toLp _)) atTop (𝓝 (ℓ φ)) := by
    have := riesz_tendsto_toLp hp hm (Lp.memLp φ) (Lp.memLp φ)
      (fun n x => by rw [hUs]; exact norm_indicator_le_norm_self _ _)
      (fun x => tendsto_const_nhds.congr' (by
        filter_upwards [hev x] with n hn
        rw [hUs, Set.indicator_of_mem hn]))
    rw [Lp.toLp_coeFn] at this
    exact (ℓ.continuous.tendsto _).comp this
  have hi : Integrable (fun x => g x * φ x) μ := hgq.integrable_mul (Lp.memLp φ)
  have e : ∀ n x, h x * s n x = (G n).indicator (fun x => g x * φ x) x := by
    intro n x
    rw [hhg, mul_comm (U x), mul_assoc, hUs]
    by_cases hx : x ∈ G n
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have t2 : Tendsto (fun n => ∫ x, h x * s n x ∂μ) atTop (𝓝 (∫ x, g x * φ x ∂μ)) := by
    simp_rw [e]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x * φ x‖)
      (fun n => hi.1.indicator (hGm n)) hi.norm
      (fun n => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
      (Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_)
    filter_upwards [hev x] with n hn
    rw [Set.indicator_of_mem hn]
  exact tendsto_nhds_unique (t1.congr fun n => hK (s n) (hsm n) n (Nat.cast_nonneg n) (hsC n)
    (hm n)) t2

theorem exists_lp_dual_rep {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞)
    (ℓ : Lp ℂ p μ →L[ℂ] ℂ) :
    ∃ g : α → ℂ, MemLp g q μ ∧ ∀ φ : Lp ℂ p μ, ℓ φ = ∫ x, g x * φ x ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hP1
  have hq : q ≠ ∞ := fun hq => hp1.ne' ((ENNReal.HolderConjugate.eq_top_iff_eq_one q p).1 hq)
  obtain ⟨w, hw0, hwm, hwi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ (ε := 1) one_ne_zero
  let U : α → ℂ := fun x => (((w x : ℝ) ^ (p.toReal)⁻¹ : ℝ) : ℂ)
  have hUm : Measurable U :=
    Complex.measurable_ofReal.comp ((measurable_coe_nnreal_real.comp hwm).pow_const _)
  have hU0 : ∀ x, U x ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (NNReal.coe_pos.2 (hw0 x)) _).ne'
  have hU : MemLp U p μ := by
    show eLpNorm U p μ < ∞
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hUm.aestronglyMeasurable]
    have e : ∀ x, ‖U x‖ₑ ^ p.toReal = (w x : ℝ≥0∞) := by
      intro x
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.rpow_inv_rpow (NNReal.coe_nonneg _) (by positivity), ENNReal.ofReal_coe_nnreal]
    simp_rw [e]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hwi.trans ENNReal.one_lt_top).ne
  obtain ⟨c, hc, hcA⟩ := riesz_exists_cmeasure hp hU ℓ
  obtain ⟨h, hhm, hhi, hhA⟩ := riesz_exists_rn c hc
  have hK := riesz_rep_bdd hp hU hhi ℓ fun A hA => (hcA A hA).symm.trans (hhA A hA)
  have hhg : ∀ x, h x = U x * (h x / U x) := fun x => (mul_div_cancel₀ (h x) (hU0 x)).symm
  have hg := riesz_memLp_dens hp hq hpq hU hUm hU0 (hhm.div hUm) hhg ℓ hK
  exact ⟨fun x => h x / U x, hg, riesz_rep_all hp hU hUm hU0 hg hhg ℓ hK⟩

end Bost.Lafforgue
