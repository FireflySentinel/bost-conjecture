module

public import Bost.Lafforgue.Poincare.EquivariantSmoothConvGraph

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

theorem smoothConv_constForm (φ : ContDiffBump (0:V)) (c : ℂ) :
    smoothConv φ (constForm (V := V) c) = constForm c := by
  funext k x
  apply ContDiffBump.normed_convolution_eq_right
  intro y _
  cases k <;> rfl

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem frmT_tendsto {ι : Type*} {l : Filter ι} {ω : ι → TForm V} {η : TForm V} {x : V}
    (h : ∀ k, Tendsto (fun i => ω i k x) l (𝓝 (η k x))) :
    Tendsto (fun i => C.frmT (ω i) x) l (𝓝 (C.frmT η x)) := by
  unfold frmT
  apply ((PiLp.continuous_toLp 2 (fun k : Fin (Module.finrank ℝ V+1) => Fib V k)).tendsto _).comp
  apply tendsto_pi_nhds.2
  intro k
  have hcont : Continuous fun b : Alt V (k : ℕ) =>
      toFib V k (b.compContinuousLinearMap ((C.frame x).symm : V →L[ℝ] V)) :=
    (continuous_toFib k).comp (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (𝕜 := ℝ) (ι := Fin (k : ℕ)) (F := ℂ) ((C.frame x).symm : V →L[ℝ] V)).continuous
  exact (hcont.tendsto _).comp (h k)

theorem chartConvRaw_tendsto {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0:V)}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) {f : V → Lam V} (hf : Continuous f) (x : V) :
    Tendsto (fun i => C.chartConvRaw (φ i) f x) l (𝓝 (f x)) := by
  rw [← congrFun (C.frmT_unfrm f) x]
  change Tendsto (fun i => C.frmT (smoothConv (φ i) (C.unfrm f)) x) l (𝓝 (C.frmT (C.unfrm f) x))
  apply C.frmT_tendsto
  intro k
  exact ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure V)) hφ (C.continuous_unfrm hf k) x

theorem cutConvRaw_tendsto {φ : ℕ → ContDiffBump (0:V)}
    (hφ : Tendsto (fun i => (φ i).rOut) atTop (𝓝 0)) {f : V → Lam V} (hf : Continuous f) (x : V) :
    Tendsto (fun n : ℕ => C.cutConvRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) f x) atTop (𝓝 (f x)) := by
  refine (C.chartConvRaw_tendsto hφ hf x).congr' ?_
  filter_upwards [GraphCutoff.eventually_cut_eq_one x] with n hn
  simp only [cutConvRaw,hn,Complex.ofReal_one,one_smul]

theorem cutConvRaw_one (R : ℝ) (φ : ContDiffBump (0:V)) :
    C.cutConvRaw (GraphCutoff.cut R) φ (C.frmT (constForm 1)) =
      C.frmT (TForm.smulFun (GraphCutoff.cut R) (constForm 1)) := by
  rw [C.cutConvRaw_frmT,smoothConv_constForm]

theorem chartConvRaw_zero_outside (φ : ContDiffBump (0:V)) {f : V → Lam V} {R : ℝ}
    (hf : ∀ y : V, R < ‖y‖ → f y = 0) {x : V} (hx : R+φ.rOut < ‖x‖) :
    C.chartConvRaw φ f x = 0 := by
  have he (k : ℕ) : smoothConv φ (C.unfrm f) k x = 0 := by
    rw [smoothConv_apply]
    have hz (z : V) : φ.normed (volume : Measure V) z • C.unfrm f k (x-z) = 0 := by
      by_cases h : φ.normed (volume : Measure V) z = 0
      · rw [h]
        exact zero_smul ℝ (C.unfrm f k (x-z))
      · have hm : z ∈ Metric.ball (0:V) φ.rOut := by
          rw [← φ.support_normed_eq (μ := (volume : Measure V))]
          exact h
        have hnorm := norm_sub_norm_le x z
        have hu : R < ‖x-z‖ := by linarith [mem_ball_zero_iff.1 hm]
        rw [C.eqf_unfrm_eq_zero (hf _ hu) k]
        ext v
        simp [ContinuousAlternatingMap.smul_apply]
    rw [show (fun z => φ.normed (volume : Measure V) z • C.unfrm f k (x-z)) = 0 from funext hz]
    exact integral_zero _ _
  rw [chartConvRaw,frmT,← WithLp.toLp_zero]
  congr 1
  funext k
  rw [frm,he,pt_zero_comp,map_zero]
  rfl

theorem cutConvRaw_norm_of_bounded {f : V → Lam V} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M)
    {A : ℝ≥0∞} (hA : A ≠ ∞) {R : ℝ} {m : V → ℝ} (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x : V, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    (hφ : ∀ x : V, ‖x‖ ≤ R → ‖C.chartConvRaw φ f x‖ₑ ≤ A * ∫⁻ z, ENNReal.ofReal (φ.normed (volume : Measure V) z)*‖f (x-z)‖ₑ ∂volume)
    (x : V) : ‖C.cutConvRaw m φ f x‖ ≤ A.toReal*M := by
  by_cases hx : ‖x‖ ≤ R
  · have he : (∫⁻ z, ENNReal.ofReal (φ.normed (volume : Measure V) z)*‖f (x-z)‖ₑ ∂volume) ≤ ENNReal.ofReal M := by
      calc
        _ ≤ (∫⁻ z, ENNReal.ofReal (φ.normed (volume : Measure V) z)*ENNReal.ofReal M ∂volume) := by
          refine lintegral_mono fun z => mul_le_mul_right ?_ _
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hf _)
        _ = _ := by
          have ha : Measurable (fun z : V => ENNReal.ofReal (φ.normed (volume : Measure V) z)) :=
            ENNReal.measurable_ofReal.comp (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous.measurable
          rw [lintegral_mul_const _ ha,
            ← ofReal_integral_eq_lintegral_ofReal (φ.integrable_normed (μ := (volume : Measure V))) (.of_forall φ.nonneg_normed),
            φ.integral_normed,ENNReal.ofReal_one,one_mul]
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) ((hφ x hx).trans (mul_le_mul_right he A))
    rw [toReal_enorm,ENNReal.toReal_mul,ENNReal.toReal_ofReal hM] at hb
    rw [cutConvRaw,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hmb x)).trans hb
  · rw [cutConvRaw,hm0 x (lt_of_not_ge hx),Complex.ofReal_zero,zero_smul,norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg hM

theorem cutConvRaw_test_tendsto {s : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    {φ : ℕ → ContDiffBump (0:V)} (hφ : Tendsto (fun i => (φ i).rOut) atTop (𝓝 0))
    (hφ1 : ∀ n, (φ n).rOut ≤ 1) {f : V → Lam V} (hf : Continuous f) (hfc : HasCompactSupport f)
    {M : ℝ} (hM : 0 ≤ M) (hMn : ∀ (n : ℕ) x, ‖C.cutConvRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) f x-f x‖ ≤ M) :
    Tendsto (fun n : ℕ => eLpNorm (fun x => wt s x • (C.cutConvRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) f x-f x)) p C.vol)
      atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := hfc.isCompact.isBounded.subset_closedBall (0:V)
  let K := Metric.closedBall (0:V) (R+1)
  let G : V → ℝ := K.indicator (fun _ => Real.exp (|s| * |R+1|)*M)
  have hG : MemLp G p C.vol := memLp_indicator_const _ measurableSet_closedBall.nullMeasurableSet _
    (Or.inr ((isCompact_closedBall (0:V) (R+1)).measure_lt_top.ne))
  have h0 (x : V) (hx : R < ‖x‖) : f x = 0 := image_eq_zero_of_notMem_tsupport fun hx' => hx.not_ge (mem_closedBall_zero_iff.1 (hR hx'))
  apply GraphCutoff.tendsto_eLpNorm_of_dominated hp0 hpt hG
  · intro n
    exact ((sch_continuous_wt s).smul ((C.cutConvRaw_continuous (GraphCutoff.contDiff_cut _).continuous (φ n) hf.locallyIntegrable).sub hf)).aestronglyMeasurable
  · intro n x
    by_cases hx : x ∈ K
    · change _ ≤ ‖K.indicator (fun _ => Real.exp (|s| * |R+1|)*M) x‖
      rw [Set.indicator_of_mem hx,Real.norm_of_nonneg (by positivity),norm_smul,
        Real.norm_of_nonneg (show 0 ≤ wt s x from (Real.exp_pos _).le)]
      have hw : wt s x ≤ Real.exp (|s| * |R+1|) := by
        apply Real.exp_le_exp.2
        calc _ ≤ |s| * ‖x‖ := by rw [← neg_mul,← abs_neg s]; exact mul_le_mul_of_nonneg_right (le_abs_self (-s)) (norm_nonneg x)
          _ ≤ _ := mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.1 hx).trans (le_abs_self _)) (abs_nonneg _)
      exact mul_le_mul hw (hMn n x) (norm_nonneg _) (Real.exp_pos _).le
    · have hx' : R+1 < ‖x‖ := lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.2 h)
      have hxc : R+(φ n).rOut < ‖x‖ := (add_le_add_right (hφ1 n) R).trans_lt hx'
      rw [cutConvRaw,C.chartConvRaw_zero_outside _ h0 hxc,smul_zero,h0 x (by linarith),sub_zero,smul_zero,norm_zero]
      exact norm_nonneg _
  · intro x
    simpa only [sub_self,smul_zero] using ((C.cutConvRaw_tendsto hφ hf x).sub_const (f x)).const_smul (wt s x)

end Chart

end Bost.Lafforgue
