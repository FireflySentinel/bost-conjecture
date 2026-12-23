module

public import Bost.Lafforgue.Poincare.EquivariantSmoothConvLp

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem locallyIntegrable_unfrm {f : V → Lam V} (hf : LocallyIntegrable f C.vol) (k : ℕ) :
    LocallyIntegrable (C.unfrm f k) volume := by
  apply locallyIntegrable_iff.2
  intro K hK
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:V)
  exact ((C.integrableOn_unfrm_ball hf k R).mono_measure C.volume_le_vol).mono_set hR

theorem chartConvRaw_continuous (φ : ContDiffBump (0:V)) {f : V → Lam V}
    (hf : LocallyIntegrable f C.vol) : Continuous (C.chartConvRaw φ f) :=
  C.pt_continuous_frmT _ fun k => (smoothConv_smooth φ (C.locallyIntegrable_unfrm hf) k).continuous

theorem chartConvRaw_congr (φ : ContDiffBump (0:V)) {f g : V → Lam V} (h : f =ᵐ[C.vol] g) :
    C.chartConvRaw φ f = C.chartConvRaw φ g := by
  unfold chartConvRaw
  congr 1
  funext k
  have he : ∀ᵐ z ∂(volume : Measure V), ∀ j, C.unfrm f j z = C.unfrm g j z :=
    ae_mono C.volume_le_vol (C.sch_unfrm_congr h)
  exact convolution_congr (lsmul ℝ ℝ) (.refl _ _) (he.mono fun z hz => hz k)

theorem chartConvRaw_add (φ : ContDiffBump (0:V)) {f g : V → Lam V} (hf : LocallyIntegrable f C.vol)
    (hg : LocallyIntegrable g C.vol) : C.chartConvRaw φ (f+g) = C.chartConvRaw φ f+C.chartConvRaw φ g := by
  unfold chartConvRaw
  rw [C.pt_unfrm_add,← C.pt_frmT_add]
  congr 1
  funext k x
  exact ((φ.hasCompactSupport_normed (μ := (volume : Measure V))).convolutionExists_left (lsmul ℝ ℝ)
    (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous (C.locallyIntegrable_unfrm hf k) x).distrib_add
    ((φ.hasCompactSupport_normed (μ := (volume : Measure V))).convolutionExists_left (lsmul ℝ ℝ)
      (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous (C.locallyIntegrable_unfrm hg k) x)

theorem chartConvRaw_smul (φ : ContDiffBump (0:V)) (c : ℂ) (f : V → Lam V) :
    C.chartConvRaw φ (c • f) = c • C.chartConvRaw φ f := by
  unfold chartConvRaw
  rw [C.pt_unfrm_smul,← C.pt_frmT_smul]
  congr 1
  funext k x
  change (smoothConv φ (c • C.unfrm f)) k x = c • (smoothConv φ (C.unfrm f)) k x
  rw [smoothConv_apply,smoothConv_apply,← integral_smul]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  simp only [Pi.smul_apply]
  exact smul_comm _ _ _

noncomputable def cutConvRaw (m : V → ℝ) (φ : ContDiffBump (0:V)) (f : V → Lam V) : V → Lam V :=
  fun x => (m x : ℂ) • C.chartConvRaw φ f x

theorem cutConvRaw_continuous {m : V → ℝ} (hm : Continuous m) (φ : ContDiffBump (0:V)) {f : V → Lam V}
    (hf : LocallyIntegrable f C.vol) : Continuous (C.cutConvRaw m φ f) :=
  (Complex.continuous_ofReal.comp hm).smul (C.chartConvRaw_continuous φ hf)

theorem cutConvRaw_bound {s : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {A : ℝ≥0∞} {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    (hb : ∀ f : V → Lam V, Measurable f →
      ∫⁻ x in Metric.closedBall (0:V) R, ‖wt s x • C.chartConvRaw φ f x‖ₑ^p.toReal ∂C.vol ≤
        A^p.toReal * ∫⁻ x, ‖wt s x • f x‖ₑ^p.toReal ∂C.vol)
    {f : V → Lam V} (hfm : Measurable f) (hf : MemLp (fun x => wt s x • f x) p C.vol) :
    eLpNorm (fun x => wt s x • C.cutConvRaw m φ f x) p C.vol ≤
      A * eLpNorm (fun x => wt s x • f x) p C.vol := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hc := C.cutConvRaw_continuous hm φ (C.locallyIntegrable_of_memLp_wt hp hpt hf)
  have hcm : AEStronglyMeasurable (fun x => wt s x • C.cutConvRaw m φ f x) C.vol :=
    ((sch_continuous_wt s).smul hc).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hcm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hf.aestronglyMeasurable]
  have he : ∫⁻ x, ‖wt s x • C.cutConvRaw m φ f x‖ₑ ^ p.toReal ∂C.vol ≤
      ∫⁻ x in Metric.closedBall (0:V) R, ‖wt s x • C.chartConvRaw φ f x‖ₑ ^ p.toReal ∂C.vol := by
    rw [← lintegral_indicator measurableSet_closedBall]
    refine lintegral_mono fun x => ?_
    by_cases hx : ‖x‖ ≤ R
    · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 hx)]
      apply ENNReal.rpow_le_rpow _ hq.le
      rw [← ofReal_norm,← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      rw [cutConvRaw,smul_comm,norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hmb x)
    · rw [Set.indicator_of_notMem (fun hy => hx (mem_closedBall_zero_iff.1 hy))]
      rw [cutConvRaw,hm0 x (lt_of_not_ge hx),Complex.ofReal_zero,zero_smul,smul_zero,enorm_zero,ENNReal.zero_rpow_of_pos hq]
  refine (ENNReal.rpow_le_rpow (he.trans (hb f hfm)) (one_div_nonneg.mpr hq.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le),← ENNReal.rpow_mul, mul_one_div_cancel hq.ne',ENNReal.rpow_one]

theorem cutConvRaw_memLp {s : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {A : ℝ≥0∞} (hA : A ≠ ∞) {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    (hb : ∀ f : V → Lam V, Measurable f →
      ∫⁻ x in Metric.closedBall (0:V) R, ‖wt s x • C.chartConvRaw φ f x‖ₑ^p.toReal ∂C.vol ≤
        A^p.toReal * ∫⁻ x, ‖wt s x • f x‖ₑ^p.toReal ∂C.vol)
    {f : V → Lam V} (hfm : Measurable f) (hf : MemLp (fun x => wt s x • f x) p C.vol) :
    MemLp (fun x => wt s x • C.cutConvRaw m φ f x) p C.vol := by
  exact (C.cutConvRaw_bound hp hpt hm hmb hm0 φ hb hfm hf).trans_lt
    (ENNReal.mul_lt_top hA.lt_top hf.eLpNorm_lt_top)

noncomputable def cutConvLin {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {A : ℝ≥0∞} (hA : A ≠ ∞) {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    (hb : ∀ f : V → Lam V, Measurable f →
      ∫⁻ x in Metric.closedBall (0:V) R, ‖wt s x • C.chartConvRaw φ f x‖ₑ^p.toReal ∂C.vol ≤
        A^p.toReal * ∫⁻ x, ‖wt s x • f x‖ₑ^p.toReal ∂C.vol) : C.wLp s p →ₗ[ℂ] C.wLp s p where
  toFun f := ⟨C.ambOf (C.cutConvRaw m φ (f : C.Amb)), C.p336_ambOf_mem_of_memLp
    (C.cutConvRaw_memLp Fact.out hpt hA hm hmb hm0 φ hb (f : C.Amb).stronglyMeasurable.measurable f.2)⟩
  map_add' f g := by
    apply Subtype.ext
    have hf := C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2
    have hg := C.locallyIntegrable_of_memLp_wt Fact.out hpt g.2
    change C.ambOf (C.cutConvRaw m φ (↑(f+g) : C.Amb)) = C.ambOf (C.cutConvRaw m φ (f : C.Amb)) + C.ambOf (C.cutConvRaw m φ (g : C.Amb))
    rw [← C.pt_ambOf_add (C.cutConvRaw_continuous hm φ hf).aestronglyMeasurable
      (C.cutConvRaw_continuous hm φ hg).aestronglyMeasurable]
    unfold cutConvRaw
    rw [Submodule.coe_add,C.chartConvRaw_congr φ (AEEqFun.coeFn_add (f : C.Amb) (g : C.Amb)),C.chartConvRaw_add φ hf hg]
    congr 1
    funext x
    simp only [Pi.add_apply,smul_add]
  map_smul' c f := by
    apply Subtype.ext
    have hf := C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2
    change C.ambOf (C.cutConvRaw m φ (↑(c • f) : C.Amb)) = c • C.ambOf (C.cutConvRaw m φ (f : C.Amb))
    rw [← C.pt_ambOf_smul c (C.cutConvRaw_continuous hm φ hf).aestronglyMeasurable]
    unfold cutConvRaw
    rw [Submodule.coe_smul,C.chartConvRaw_congr φ (AEEqFun.coeFn_smul c (f : C.Amb)),C.chartConvRaw_smul]
    congr 1
    funext x
    rw [Pi.smul_apply,Pi.smul_apply,smul_comm]

theorem cutConvLin_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {A : ℝ≥0∞} (hA : A ≠ ∞) {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    (hb : ∀ f : V → Lam V, Measurable f →
      ∫⁻ x in Metric.closedBall (0:V) R, ‖wt s x • C.chartConvRaw φ f x‖ₑ^p.toReal ∂C.vol ≤
        A^p.toReal * ∫⁻ x, ‖wt s x • f x‖ₑ^p.toReal ∂C.vol) (f : C.wLp s p) :
    ((C.cutConvLin hpt hA hm hmb hm0 φ hb f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw m φ (f : C.Amb) :=
  C.pt_coe_ambOf (C.cutConvRaw_continuous hm φ (C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2)).aestronglyMeasurable

noncomputable def cutConvOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {A : ℝ≥0∞} (hA : A ≠ ∞) {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    (hb : ∀ f : V → Lam V, Measurable f →
      ∫⁻ x in Metric.closedBall (0:V) R, ‖wt s x • C.chartConvRaw φ f x‖ₑ^p.toReal ∂C.vol ≤
        A^p.toReal * ∫⁻ x, ‖wt s x • f x‖ₑ^p.toReal ∂C.vol) : C.wLp s p →L[ℂ] C.wLp s p :=
  (C.cutConvLin hpt hA hm hmb hm0 φ hb).mkContinuous A.toReal (by
    intro f
    have he := C.cutConvLin_coe hpt hA hm hmb hm0 φ hb f
    rw [C.norm_wLp,C.norm_wLp,eLpNorm_congr_ae (he.mono fun x hx => congrArg (fun u : Lam V => wt s x • u) hx)]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hA f.2.eLpNorm_ne_top)
      (C.cutConvRaw_bound Fact.out hpt hm hmb hm0 φ hb (f : C.Amb).stronglyMeasurable.measurable f.2)).trans_eq ENNReal.toReal_mul)

end Chart

end Bost.Lafforgue
