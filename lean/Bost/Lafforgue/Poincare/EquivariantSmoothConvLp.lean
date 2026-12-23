module

public import Bost.Lafforgue.Poincare.EquivariantSmoothConvBounds
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem lintegral_volDensity (F : V → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂C.vol = ∫⁻ x, ENNReal.ofReal (C.volumeDensity x)*F x ∂volume := by
  unfold Chart.vol
  exact lintegral_withDensity_eq_lintegral_mul _ (ENNReal.measurable_ofReal.comp C.continuous_absDet.measurable) hF

theorem setLIntegral_volDensity (F : V → ℝ≥0∞) (hF : Measurable F) {A : Set V} (hA : MeasurableSet A) :
    ∫⁻ x in A, F x ∂C.vol = ∫⁻ x in A, ENNReal.ofReal (C.volumeDensity x)*F x ∂volume := by
  unfold Chart.vol
  exact setLIntegral_withDensity_eq_setLIntegral_mul _ (ENNReal.measurable_ofReal.comp C.continuous_absDet.measurable) hF hA

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem wt_le_shift (s : ℝ) (x y : V) (hxy : Dist.dist x y ≤ 1) : wt s x ≤ Real.exp |s| * wt s y := by
  unfold wt
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h : |‖x‖-‖y‖| ≤ 1 := (abs_norm_sub_norm_le x y).trans (by rwa [← dist_eq_norm])
  have h' : |s*(‖x‖-‖y‖)| ≤ |s| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h
  linarith [neg_abs_le (s*(‖x‖-‖y‖))]

theorem conv_lintegral_local {R δ : ℝ} (_hδ : 0 < δ) (_hδ1 : δ ≤ 1)
    (hDensity : ∀ x y : V, ‖x‖ ≤ R → Dist.dist x y < δ → C.volumeDensity x ≤ 2*C.volumeDensity y)
    (φ : ContDiffBump (0:V)) (hφ : φ.rOut ≤ δ) (F : V → ℝ≥0∞) (hF : Measurable F) (q : ℝ) (hq : 1 ≤ q) :
    ∫⁻ x in Metric.closedBall (0:V) R, (∫⁻ z, ENNReal.ofReal (φ.normed (volume : Measure V) z)*F (x-z) ∂volume)^q ∂C.vol ≤
      2*∫⁻ x, F x^q ∂C.vol := by
  let a := fun z : V => ENNReal.ofReal (φ.normed volume z)
  have ha : Measurable a := ENNReal.measurable_ofReal.comp (φ.contDiff_normed (n := ⊤)).continuous.measurable
  have ha1 : ∫⁻ z, a z ∂(volume : Measure V) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (φ.integrable_normed (μ := (volume : Measure V))) (.of_forall φ.nonneg_normed)]
    rw [φ.integral_normed,ENNReal.ofReal_one]
  let L := fun x : V => ∫⁻ z, a z*F (x-z) ^ q ∂volume
  have hm : Measurable (fun z : V × V => a z.2 * F (z.1-z.2)^q) :=
    (ha.comp measurable_snd).mul ((hF.comp (measurable_fst.sub measurable_snd)).pow_const q)
  have hL : Measurable L := hm.lintegral_prod_right'
  have hpt (x : V) : (∫⁻ z, a z*F (x-z) ∂(volume : Measure V))^q ≤ L x := by
    have hm' : Measurable (fun z : V => F (x-z)) := hF.comp (measurable_const.sub measurable_id)
    have h := sch_lintegral_holder (volume : Measure V) ha.aemeasurable hm'.aemeasurable hq
    rw [ha1,ENNReal.one_rpow,one_mul] at h
    exact h
  calc _ ≤ ∫⁻ x in Metric.closedBall (0:V) R, L x ∂C.vol := lintegral_mono hpt
    _ = ∫⁻ x in Metric.closedBall (0:V) R, ∫⁻ z, ENNReal.ofReal (C.volumeDensity x)*(a z*F (x-z)^q) ∂volume ∂volume := by
      rw [C.setLIntegral_volDensity L hL measurableSet_closedBall]
      refine lintegral_congr fun x => ?_
      dsimp [L]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ z, ∫⁻ x in Metric.closedBall (0:V) R, ENNReal.ofReal (C.volumeDensity x)*(a z*F (x-z)^q) ∂volume ∂volume := by
      have mh : Measurable (fun t : V × V => ENNReal.ofReal (C.volumeDensity t.1)*(a t.2*F (t.1-t.2)^q)) :=
        (ENNReal.measurable_ofReal.comp (C.continuous_absDet.measurable.comp measurable_fst)).mul hm
      exact lintegral_lintegral_swap (f := fun x z => ENNReal.ofReal (C.volumeDensity x)*(a z*F (x-z)^q)) mh.aemeasurable
    _ ≤ ∫⁻ z, a z*(2*∫⁻ x, F x^q ∂C.vol) ∂volume := by
      refine lintegral_mono fun z => ?_
      by_cases hz : a z = 0
      · simp [hz]
      · have hz' : φ.normed (volume : Measure V) z ≠ 0 := fun h => hz (by simp [a,h])
        have hzB : z ∈ Metric.ball (0:V) φ.rOut := by rw [← φ.support_normed_eq (μ := (volume : Measure V))]; exact hz'
        have hzn := (mem_ball_zero_iff.1 hzB).trans_le hφ
        have hb (x : V) (hx : x ∈ Metric.closedBall (0:V) R) :
            ENNReal.ofReal (C.volumeDensity x)*(a z*F (x-z)^q) ≤ a z*(2*(ENNReal.ofReal (C.volumeDensity (x-z))*F (x-z)^q)) := by
          have hxy : Dist.dist x (x-z) < δ := by simpa [dist_eq_norm,sub_sub_cancel] using hzn
          have hd := ENNReal.ofReal_le_ofReal (hDensity x (x-z) (mem_closedBall_zero_iff.1 hx) hxy)
          rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at hd
          exact (mul_le_mul_left hd _).trans_eq (by ring)
        calc _ ≤ ∫⁻ x in Metric.closedBall (0:V) R, a z*(2*(ENNReal.ofReal (C.volumeDensity (x-z))*F (x-z)^q)) ∂volume := setLIntegral_mono' measurableSet_closedBall hb
          _ ≤ ∫⁻ x, a z*(2*(ENNReal.ofReal (C.volumeDensity (x-z))*F (x-z)^q)) ∂volume := lintegral_mono' Measure.restrict_le_self le_rfl
          _ = _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
            rw [lintegral_sub_right_eq_self (f := fun x => ENNReal.ofReal (C.volumeDensity x)*F x^q)]
            rw [← C.lintegral_volDensity (fun x => F x^q) (hF.pow_const q)]
    _ = _ := by rw [lintegral_mul_const _ ha,ha1,one_mul]

theorem chartConv_weighted_lintegral_bound : ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ R : ℝ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ φ : ContDiffBump (0:V), φ.rOut ≤ δ → ∀ (s q : ℝ), 1 ≤ q → ∀ f : V → Lam V, Measurable f →
      ∫⁻ x in Metric.closedBall (0:V) R, ‖wt s x • C.chartConvRaw φ f x‖ₑ^q ∂C.vol ≤
        (A*ENNReal.ofReal (Real.exp |s|))^q * ∫⁻ x, ‖wt s x • f x‖ₑ^q ∂C.vol := by
  obtain ⟨A,hA,hAb⟩ := C.chartConv_local_bound
  refine ⟨A*2,ENNReal.mul_ne_top hA (by norm_num),fun R => ?_⟩
  obtain ⟨δ,hδ,hδ1,hDensity,hR⟩ := hAb R
  refine ⟨δ,hδ,hδ1,fun φ hφ s q hq f hf => ?_⟩
  have hq0 : 0 ≤ q := by linarith
  let a := fun z : V => ENNReal.ofReal (φ.normed volume z)
  let W := fun x : V => ‖wt s x • f x‖ₑ
  let E := ENNReal.ofReal (Real.exp |s|)
  have hW : Measurable W := ((sch_continuous_wt s).measurable.smul hf).enorm
  have he (x : V) (hx : x ∈ Metric.closedBall (0:V) R) :
      ‖wt s x • C.chartConvRaw φ f x‖ₑ ≤ A*E*(∫⁻ z, a z*W (x-z) ∂volume) := by
    rw [sch_enorm_wt_smul]
    calc _ ≤ ENNReal.ofReal (wt s x)*(A*∫⁻ z, a z*‖f (x-z)‖ₑ ∂volume) :=
      mul_le_mul_right (hR φ hφ f x (mem_closedBall_zero_iff.1 hx)) _
      _ = A*∫⁻ z, ENNReal.ofReal (wt s x)*(a z*‖f (x-z)‖ₑ) ∂volume := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
      _ ≤ A*∫⁻ z, E*(a z*W (x-z)) ∂volume := by
        apply mul_le_mul_right
        refine lintegral_mono fun z => ?_
        by_cases hz : a z = 0
        · simp [hz]
        · have hz' : φ.normed (volume : Measure V) z ≠ 0 := fun h => hz (by simp [a,h])
          have hzb : z ∈ Metric.ball (0:V) φ.rOut := by rw [← φ.support_normed_eq (μ := (volume : Measure V))]; exact hz'
          have hd' : Dist.dist x (x-z) ≤ 1 := by
            have h := (mem_ball_zero_iff.1 hzb).le.trans (hφ.trans hδ1)
            simpa [dist_eq_norm,sub_sub_cancel] using h
          have hwt := ENNReal.ofReal_le_ofReal (wt_le_shift s x (x-z) hd')
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at hwt
          dsimp [W]
          rw [sch_enorm_wt_smul]
          exact (mul_le_mul_left hwt _).trans_eq (by ring)
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc]
  calc
    _ ≤ (∫⁻ x in Metric.closedBall (0:V) R, (A*E)^q*(∫⁻ z, a z*W (x-z) ∂volume)^q ∂C.vol) := by
      refine setLIntegral_mono' measurableSet_closedBall fun x hx => ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0]
      exact ENNReal.rpow_le_rpow (he x hx) hq0
    _ = (A*E)^q * (∫⁻ x in Metric.closedBall (0:V) R, (∫⁻ z, a z*W (x-z) ∂volume)^q ∂C.vol) := by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top))]
    _ ≤ (A*E)^q*(2*∫⁻ x, W x^q ∂C.vol) := mul_le_mul_right (C.conv_lintegral_local hδ hδ1 hDensity φ hφ W hW q hq) _
    _ ≤ (A*E)^q*(2^q*∫⁻ x, W x^q ∂C.vol) := mul_le_mul_right (mul_le_mul_left (ENNReal.le_rpow_self_of_one_le (by norm_num) hq) _) _
    _ = _ := by simp only [ENNReal.mul_rpow_of_nonneg _ _ hq0]; dsimp [E,W]; ring

end Chart

end Bost.Lafforgue
