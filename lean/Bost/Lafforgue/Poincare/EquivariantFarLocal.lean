module

public import Bost.Lafforgue.Poincare.BoundsGeo
public import Bost.Lafforgue.Poincare.BoundsHolder

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfL_wt_le {s S ρ : ℝ} (hs : |s| ≤ S) {x w : V} (hxw : C.dist x w ≤ ρ) :
    wt s x ≤ Real.exp (S * ρ) * wt s w := by
  rw [wt, wt, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := C.sch_abs_norm_sub_le x w
  have h2 : |s| * |‖x‖ - ‖w‖| ≤ S * ρ :=
    mul_le_mul hs (h1.trans hxw) (abs_nonneg _) ((abs_nonneg s).trans hs)
  have h3 : s * ‖w‖ - s * ‖x‖ ≤ |s| * |‖x‖ - ‖w‖| := by
    rw [← mul_sub, abs_sub_comm, ← abs_mul]
    exact le_abs_self _
  linarith

theorem eqfL_measurable_avg {ρ : ℝ} {H : V → ℝ≥0∞} (hH : Measurable H) :
    Measurable fun x => ∫⁻ w in {w | C.dist x w ≤ ρ}, H w ∂C.vol := by
  have hS : MeasurableSet {q : V × V | C.dist q.1 q.2 ≤ ρ} :=
    (isClosed_le C.continuous_dist continuous_const).measurableSet
  have hm : Measurable fun q : V × V => {q : V × V | C.dist q.1 q.2 ≤ ρ}.indicator (fun q => H q.2) q :=
    (hH.comp measurable_snd).indicator hS
  have e : (fun x => ∫⁻ w in {w | C.dist x w ≤ ρ}, H w ∂C.vol) =
      fun x => ∫⁻ w, {q : V × V | C.dist q.1 q.2 ≤ ρ}.indicator (fun q => H q.2) (x, w) ∂C.vol := by
    funext x
    have hmeas : MeasurableSet {w : V | C.dist x w ≤ ρ} := C.sch_measurableSet_ball x ρ
    rw [← lintegral_indicator hmeas]
    rfl
  rw [e]
  exact hm.lintegral_prod_right'

theorem eqfL_swap {ρ : ℝ} {G : V → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, ∫⁻ w in {w | C.dist x w ≤ ρ}, G w ∂C.vol ∂C.vol =
      C.vol (Metric.closedBall 0 ρ) * ∫⁻ w, G w ∂C.vol := by
  have hS : MeasurableSet {q : V × V | C.dist q.1 q.2 ≤ ρ} :=
    (isClosed_le C.continuous_dist continuous_const).measurableSet
  have hm : Measurable fun q : V × V => {q : V × V | C.dist q.1 q.2 ≤ ρ}.indicator (fun q => G q.2) q :=
    (hG.comp measurable_snd).indicator hS
  have e1 : ∀ x, ∫⁻ w in {w | C.dist x w ≤ ρ}, G w ∂C.vol =
      ∫⁻ w, {q : V × V | C.dist q.1 q.2 ≤ ρ}.indicator (fun q => G q.2) (x, w) ∂C.vol := by
    intro x
    have hmeas : MeasurableSet {w : V | C.dist x w ≤ ρ} := C.sch_measurableSet_ball x ρ
    rw [← lintegral_indicator hmeas]
    rfl
  have e2 : ∀ w, ∫⁻ x, {q : V × V | C.dist q.1 q.2 ≤ ρ}.indicator (fun q => G q.2) (x, w) ∂C.vol =
      G w * C.vol (Metric.closedBall 0 ρ) := by
    intro w
    have hset : {x : V | C.dist x w ≤ ρ} = C.schBall w ρ := by
      ext x
      show C.dist x w ≤ ρ ↔ C.dist w x ≤ ρ
      rw [C.dist_comm]
    have h : (fun x => {q : V × V | C.dist q.1 q.2 ≤ ρ}.indicator (fun q => G q.2) (x, w)) =
        (C.schBall w ρ).indicator (fun _ => G w) := by
      rw [← hset]
      rfl
    rw [h, lintegral_indicator_const (C.sch_measurableSet_ball w ρ), C.sch_vol_ball]
  simp_rw [e1]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [e2]
  rw [lintegral_mul_const' _ _ (C.sch_vol_lt_top_of_isCompact (isCompact_closedBall 0 ρ)).ne,
    mul_comm]

theorem eqfL_pointwise {s S ρ q : ℝ} (hs : |s| ≤ S) (hq : 1 ≤ q) {H : V → ℝ≥0∞}
    (hH : Measurable H) (x : V) :
    (ENNReal.ofReal (wt s x) * ∫⁻ w in {w | C.dist x w ≤ ρ}, H w ∂C.vol) ^ q ≤
      ENNReal.ofReal (Real.exp (S * ρ)) ^ q * C.vol (Metric.closedBall 0 ρ) ^ (q - 1) *
        ∫⁻ w in {w | C.dist x w ≤ ρ}, (ENNReal.ofReal (wt s w) * H w) ^ q ∂C.vol := by
  have hq0 : 0 ≤ q := by linarith
  have hBm : MeasurableSet {w | C.dist x w ≤ ρ} := C.sch_measurableSet_ball x ρ
  have hvol : C.vol {w | C.dist x w ≤ ρ} = C.vol (Metric.closedBall 0 ρ) := C.sch_vol_ball x ρ
  have hhol := sch_lintegral_holder (C.vol.restrict {w | C.dist x w ≤ ρ})
    (a := fun _ => (1 : ℝ≥0∞)) (H := H) aemeasurable_const hH.aemeasurable hq
  simp only [one_mul, lintegral_const, Measure.restrict_apply_univ, hvol] at hhol
  have hc : ENNReal.ofReal (wt s x) ^ q ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top
  have hc' : ENNReal.ofReal (Real.exp (S * ρ)) ^ q ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
  calc ENNReal.ofReal (wt s x) ^ q * (∫⁻ w in {w | C.dist x w ≤ ρ}, H w ∂C.vol) ^ q
      ≤ ENNReal.ofReal (wt s x) ^ q * (C.vol (Metric.closedBall 0 ρ) ^ (q - 1) *
          ∫⁻ w in {w | C.dist x w ≤ ρ}, H w ^ q ∂C.vol) := mul_le_mul_right hhol _
    _ = C.vol (Metric.closedBall 0 ρ) ^ (q - 1) *
          ∫⁻ w in {w | C.dist x w ≤ ρ}, ENNReal.ofReal (wt s x) ^ q * H w ^ q ∂C.vol := by
        rw [lintegral_const_mul' _ _ hc]
        ring
    _ ≤ C.vol (Metric.closedBall 0 ρ) ^ (q - 1) *
          ∫⁻ w in {w | C.dist x w ≤ ρ}, ENNReal.ofReal (Real.exp (S * ρ)) ^ q *
            (ENNReal.ofReal (wt s w) * H w) ^ q ∂C.vol := by
        refine mul_le_mul_right (setLIntegral_mono' hBm fun w hw => ?_) _
        have hw' : C.dist x w ≤ ρ := hw
        have e : ENNReal.ofReal (Real.exp (S * ρ)) ^ q * (ENNReal.ofReal (wt s w) * H w) ^ q =
            ENNReal.ofReal (Real.exp (S * ρ) * wt s w) ^ q * H w ^ q := by
          rw [ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal (wt s w)) (H w) hq0, ← mul_assoc,
            ← ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal (Real.exp (S * ρ)))
              (ENNReal.ofReal (wt s w)) hq0, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [e]
        exact mul_le_mul_left
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (C.eqfL_wt_le hs hw')) hq0) _
    _ = _ := by
        rw [lintegral_const_mul' _ _ hc']
        ring

omit [MeasurableSpace V] [BorelSpace V] in
theorem eqfL_enorm_wt_smul (s : ℝ) (A : V) (v : Lam V) :
    ‖wt s A • v‖ₑ = ENNReal.ofReal (wt s A) * ‖v‖ₑ := by
  have h0 : 0 ≤ wt s A := (Real.exp_pos _).le
  rw [enorm_smul, Real.enorm_of_nonneg h0]

theorem local_avg_bound (ρ S : ℝ) : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ (s : ℝ) (p : ℝ≥0∞), |s| ≤ S → 1 ≤ p →
    p ≠ ∞ → ∀ f : V → Lam V, AEStronglyMeasurable f C.vol →
      eLpNorm (fun x => ENNReal.ofReal (wt s x) * ∫⁻ w in {w | C.dist x w ≤ ρ}, ‖f w‖ₑ ∂C.vol)
          p C.vol ≤ M * eLpNorm (fun A => wt s A • f A) p C.vol := by
  have hvt : C.vol (Metric.closedBall 0 ρ) ≠ ∞ :=
    (C.sch_vol_lt_top_of_isCompact (isCompact_closedBall 0 ρ)).ne
  refine ⟨ENNReal.ofReal (Real.exp (S * ρ)) * C.vol (Metric.closedBall 0 ρ),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvt, fun s p hs hp1 hpt f hf => ?_⟩
  have hgm : StronglyMeasurable (hf.mk f) := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[C.vol] hf.mk f := hf.ae_eq_mk
  have hH : Measurable fun w => ‖hf.mk f w‖ₑ := hgm.measurable.enorm
  have hAx : ∀ x, ∫⁻ w in {w | C.dist x w ≤ ρ}, ‖f w‖ₑ ∂C.vol =
      ∫⁻ w in {w | C.dist x w ≤ ρ}, ‖hf.mk f w‖ₑ ∂C.vol :=
    fun x => lintegral_congr_ae (ae_restrict_of_ae (hfg.mono fun w hw => by simp only [hw]))
  have hE : eLpNorm (fun A => wt s A • f A) p C.vol = eLpNorm (fun A => wt s A • hf.mk f A) p C.vol :=
    eLpNorm_congr_ae (hfg.mono fun A hA => by simp only [hA])
  simp_rw [hAx]
  rw [hE]
  have hwc : Continuous fun A : V => wt s A := by
    unfold wt
    fun_prop
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp1
  have hq0 : 0 < p.toReal := by linarith
  have hFm : Measurable fun x =>
      ENNReal.ofReal (wt s x) * ∫⁻ w in {w | C.dist x w ≤ ρ}, ‖hf.mk f w‖ₑ ∂C.vol :=
    (ENNReal.measurable_ofReal.comp hwc.measurable).mul (C.eqfL_measurable_avg hH)
  have hGm : Measurable fun w => (ENNReal.ofReal (wt s w) * ‖hf.mk f w‖ₑ) ^ p.toReal :=
    ((ENNReal.measurable_ofReal.comp hwc.measurable).mul hH).pow_const _
  have hWm : AEStronglyMeasurable (fun A => wt s A • hf.mk f A) C.vol :=
    hwc.aestronglyMeasurable.smul hgm.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hFm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hWm]
  simp only [enorm_eq_self, eqfL_enorm_wt_smul]
  have hint : ∫⁻ x, (ENNReal.ofReal (wt s x) *
        ∫⁻ w in {w | C.dist x w ≤ ρ}, ‖hf.mk f w‖ₑ ∂C.vol) ^ p.toReal ∂C.vol ≤
      (ENNReal.ofReal (Real.exp (S * ρ)) * C.vol (Metric.closedBall 0 ρ)) ^ p.toReal *
        ∫⁻ w, (ENNReal.ofReal (wt s w) * ‖hf.mk f w‖ₑ) ^ p.toReal ∂C.vol := by
    have hc : ENNReal.ofReal (Real.exp (S * ρ)) ^ p.toReal *
        C.vol (Metric.closedBall 0 ρ) ^ (p.toReal - 1) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) hvt)
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (S * ρ)) ^ p.toReal *
          C.vol (Metric.closedBall 0 ρ) ^ (p.toReal - 1) *
          ∫⁻ w in {w | C.dist x w ≤ ρ}, (ENNReal.ofReal (wt s w) * ‖hf.mk f w‖ₑ) ^ p.toReal ∂C.vol
            ∂C.vol := lintegral_mono fun x => C.eqfL_pointwise hs hq1 hH x
      _ = ENNReal.ofReal (Real.exp (S * ρ)) ^ p.toReal *
          C.vol (Metric.closedBall 0 ρ) ^ (p.toReal - 1) *
          (C.vol (Metric.closedBall 0 ρ) *
            ∫⁻ w, (ENNReal.ofReal (wt s w) * ‖hf.mk f w‖ₑ) ^ p.toReal ∂C.vol) := by
        rw [lintegral_const_mul' _ _ hc, C.eqfL_swap hGm]
      _ = _ := by
        have hv : C.vol (Metric.closedBall 0 ρ) ^ (p.toReal - 1) * C.vol (Metric.closedBall 0 ρ) =
            C.vol (Metric.closedBall 0 ρ) ^ p.toReal := by
          calc C.vol (Metric.closedBall 0 ρ) ^ (p.toReal - 1) * C.vol (Metric.closedBall 0 ρ)
              = C.vol (Metric.closedBall 0 ρ) ^ (p.toReal - 1) *
                  C.vol (Metric.closedBall 0 ρ) ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
            _ = C.vol (Metric.closedBall 0 ρ) ^ (p.toReal - 1 + 1) :=
                (ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one).symm
            _ = C.vol (Metric.closedBall 0 ρ) ^ p.toReal := by rw [sub_add_cancel]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← hv]
        ring
  refine (ENNReal.rpow_le_rpow hint (by positivity : 0 ≤ 1 / p.toReal)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p.toReal), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

end Chart

end Bost.Lafforgue
