module

public import Bost.Almost.WeightedNormContinuity
public import Bost.Lafforgue.Poincare.EquivariantWeightTwist

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

theorem integrable_radialMoment_of_memLp {f : V → Lam V} {s p : ℝ} (hp : 0 < p)
    (hf : MemLp (fun x => wt s x • f x) (ENNReal.ofReal p) C.vol) :
    Integrable (radialMomentIntegrand f (s*p) p) C.vol := by
  have h := hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h
  refine h.congr (Eventually.of_forall fun x => ?_)
  change ‖Real.exp (-(s*‖x‖)) • f x‖ ^ p = _
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _),← Real.exp_mul]
  unfold radialMomentIntegrand
  congr 2
  ring

theorem exists_radialMoments_open {f : V → Lam V}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (b : ℝ × Ioi (0:ℝ))
    (hb : (b.1*b.2.val,b.2.val) ∈ U)
    (hmem : ∀ w ∈ U, 0 < w.2 → MemLp (fun x => wt (w.1/w.2) x • f x) (ENNReal.ofReal w.2) C.vol) :
    ∃ a₀ p₀ p₁ : ℝ, 0 < p₀ ∧ p₀ < b.2.val ∧ b.2.val < p₁ ∧ a₀ < b.1*b.2.val ∧
      Integrable (radialMomentIntegrand f a₀ p₀) C.vol ∧ Integrable (radialMomentIntegrand f a₀ p₁) C.vol := by
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU _ hb
  let δ := min (r/2) (b.2.val/2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos b.2.property)
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδp : δ < b.2.val := (min_le_right _ _).trans_lt (half_lt_self b.2.property)
  let a := b.1*b.2.val-δ
  let p₀ := b.2.val-δ
  let p₁ := b.2.val+δ
  have h₀ : 0 < p₀ := sub_pos.mpr hδp
  have h₁ : 0 < p₁ := add_pos b.2.property hδ
  have hm₀ : (a,p₀) ∈ U := hrU (by
    rw [Metric.mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff]
    change ‖a-b.1*b.2.val‖ < r ∧ ‖p₀-b.2.val‖ < r
    have ha : a-b.1*b.2.val = -δ := by dsimp [a]; ring
    have hp : p₀-b.2.val = -δ := by dsimp [p₀]; ring
    simp only [ha,hp,Real.norm_eq_abs,abs_neg,abs_of_pos hδ]
    exact ⟨hδr,hδr⟩)
  have hm₁ : (a,p₁) ∈ U := hrU (by
    rw [Metric.mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff]
    change ‖a-b.1*b.2.val‖ < r ∧ ‖p₁-b.2.val‖ < r
    have ha : a-b.1*b.2.val = -δ := by dsimp [a]; ring
    have hp : p₁-b.2.val = δ := by dsimp [p₁]; ring
    simp only [ha,hp,Real.norm_eq_abs,abs_neg,abs_of_pos hδ]
    exact ⟨hδr,hδr⟩)
  have hI₀ := C.integrable_radialMoment_of_memLp h₀ (hmem (a,p₀) hm₀ h₀)
  have hI₁ := C.integrable_radialMoment_of_memLp h₁ (hmem (a,p₁) hm₁ h₁)
  rw [div_mul_cancel₀ _ h₀.ne'] at hI₀
  rw [div_mul_cancel₀ _ h₁.ne'] at hI₁
  exact ⟨a,p₀,p₁,h₀,sub_lt_self _ hδ,lt_add_of_pos_right _ hδ,sub_lt_self _ hδ,hI₀,hI₁⟩

theorem continuousAt_testWeightedNorm_open {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (b : ℝ × Ioi (0:ℝ))
    (hb : (b.1*b.2.val,b.2.val) ∈ U)
    (hmem : ∀ w ∈ U, 0 < w.2 → MemLp (fun x => wt (w.1/w.2) x • f x) (ENNReal.ofReal w.2) C.vol) :
    ContinuousAt (C.testWeightedNorm f) b := by
  obtain ⟨a,p₀,p₁,h₀,hbp₀,hbp₁,hba,hI₀,hI₁⟩ := C.exists_radialMoments_open hU b hb hmem
  have hcont := C.continuousOn_testWeightedNorm hf h₀ hI₀ hI₁
  apply hcont.continuousAt
  have hA : Continuous fun w : ℝ × Ioi (0:ℝ) => w.1*w.2.val :=
    continuous_fst.mul (continuous_subtype_val.comp continuous_snd)
  have hP : Continuous fun w : ℝ × Ioi (0:ℝ) => w.2.val := continuous_subtype_val.comp continuous_snd
  have haev : ∀ᶠ w in 𝓝 b, a < w.1*w.2.val := hA.tendsto b (Ioi_mem_nhds hba)
  have hp0ev : ∀ᶠ w in 𝓝 b, p₀ < w.2.val := hP.tendsto b (Ioi_mem_nhds hbp₀)
  have hp1ev : ∀ᶠ w in 𝓝 b, w.2.val < p₁ := hP.tendsto b (Iio_mem_nhds hbp₁)
  filter_upwards [haev,hp0ev,hp1ev] with w hw hp0 hp1
  exact ⟨hw.le,hp0.le,hp1.le⟩

def thetaRawMomentRegion (a : ℝ) : Set (ℝ × ℝ) :=
  {b | 1 < b.2 ∧ 0 < b.1+a*b.2 ∧ ((Module.finrank ℝ V : ℝ)-1)*Real.sqrt C.curv < b.1+a*b.2}

omit [MeasurableSpace V] [BorelSpace V] in
theorem isOpen_thetaRawMomentRegion (a : ℝ) : IsOpen (C.thetaRawMomentRegion a) := by
  have h : Continuous fun b : ℝ × ℝ => b.1+a*b.2 := continuous_fst.add (continuous_const.mul continuous_snd)
  exact (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_const h).inter (isOpen_lt continuous_const h))

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaRawMomentRegion_region {a : ℝ} {b : ℝ × ℝ} (hb : b ∈ C.thetaRawMomentRegion a) :
    C.region (b.1/b.2+a) (ENNReal.ofReal b.2) := by
  have hp : 0 < b.2 := zero_lt_one.trans hb.1
  refine ⟨ENNReal.one_lt_ofReal.mpr hb.1,ENNReal.ofReal_ne_top,?_,?_⟩
  · apply (mul_pos_iff_of_pos_right hp).mp
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    exact hb.2.1
  · rw [ENNReal.toReal_ofReal hp.le,add_mul,div_mul_cancel₀ _ hp.ne']
    exact hb.2.2

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaRaw_sub_radial_bound (f : V → Lam V) (a s p a₀ p₀ p₁ : ℝ)
    (ha : |a| ≤ 1) (hp₀ : 0 ≤ p₀) (hp : p ∈ Icc p₀ p₁) (hs : a₀ ≤ (s-|a|)*p) (x : V) :
    ‖wt s x • (thetaRaw a f x - f x)‖ ^ p ≤
      (2*Real.exp 1)^p₁*(radialMomentIntegrand f a₀ p₀ x+radialMomentIntegrand f a₀ p₁ x) := by
  have hρ := th_rhoP_bounds x
  have hρ₀ : 0 ≤ rhoP x := (norm_nonneg x).trans hρ.1
  have hax : -(a*rhoP x) ≤ |a| *‖x‖+1 := by
    calc
      _ ≤ |a| *rhoP x := by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs a) hρ₀
      _ ≤ |a| *(‖x‖+1) := mul_le_mul_of_nonneg_left hρ.2 (abs_nonneg _)
      _ ≤ _ := by nlinarith
  have he : Real.exp (-(a*rhoP x))+1 ≤ 2*Real.exp (|a| *‖x‖+1) := by
    have h := Real.exp_le_exp.mpr hax
    have h' : 1 ≤ Real.exp (|a| *‖x‖+1) := Real.one_le_exp (by positivity)
    linarith
  have hu : ‖wt s x • (thetaRaw a f x-f x)‖ ≤
      (2*Real.exp 1)*(Real.exp (-((s-|a|)*‖x‖))*‖f x‖) := by
    rw [norm_smul,wt,Real.norm_of_nonneg (Real.exp_pos _).le]
    have h := norm_sub_le (thetaRaw a f x) (f x)
    rw [thetaRaw,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← add_one_mul] at h
    calc
      _ ≤ Real.exp (-(s*‖x‖))*((Real.exp (-(a*rhoP x))+1)*‖f x‖) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ ≤ Real.exp (-(s*‖x‖))*((2*Real.exp (|a| *‖x‖+1))*‖f x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (Real.exp_pos _).le
      _ = _ := by
        rw [Real.exp_add,show -((s-|a|)*‖x‖) = -(s*‖x‖)+|a| *‖x‖ by ring,Real.exp_add]
        ring
  have hp' : 0 ≤ p := hp₀.trans hp.1
  have hM : 0 ≤ 2*Real.exp 1 := by positivity
  have hM₁ : 1 ≤ 2*Real.exp 1 := by nlinarith [Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)]
  have hpow : ‖wt s x • (thetaRaw a f x-f x)‖ ^ p ≤
      (2*Real.exp 1)^p * radialMomentIntegrand f ((s-|a|)*p) p x := by
    refine (Real.rpow_le_rpow (norm_nonneg _) hu hp').trans_eq ?_
    rw [Real.mul_rpow hM (by positivity),Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _),← Real.exp_mul]
    unfold radialMomentIntegrand
    congr 3
    ring
  have hb := radialMomentIntegrand_bound f hs hp₀ hp x
  rw [Real.norm_of_nonneg (radialMomentIntegrand_nonneg f _ _ x)] at hb
  exact hpow.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hM₁ hp.2) hb
    (radialMomentIntegrand_nonneg f _ _ x) (Real.rpow_nonneg hM _))

theorem tendsto_thetaRaw_sub_weightedNorm {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol)
    (b : ℝ × Ioi (0:ℝ)) {a₀ p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hlo : p₀ < b.2.val) (hhi : b.2.val < p₁)
    (ha₀ : a₀ < b.1*b.2.val) (h₀ : Integrable (radialMomentIntegrand f a₀ p₀) C.vol)
    (h₁ : Integrable (radialMomentIntegrand f a₀ p₁) C.vol) :
    Tendsto (fun z : ℝ × (ℝ × Ioi (0:ℝ)) => C.testWeightedNorm (thetaRaw z.1 f - f) z.2) (𝓝 (0,b)) (𝓝 0) := by
  let X := ℝ × (ℝ × Ioi (0:ℝ))
  let F (z : X) (x : V) : ℝ := ‖wt z.2.1 x • (thetaRaw z.1 f x-f x)‖ ^ z.2.2.val
  have hA : Continuous fun z : X => (z.2.1-|z.1|)*z.2.2.val := by fun_prop
  have hP : Continuous fun z : X => z.2.2.val := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have haev : ∀ᶠ z : X in 𝓝 (0,b), a₀ < (z.2.1-|z.1|)*z.2.2.val :=
    hA.tendsto _ (Ioi_mem_nhds (by simpa using ha₀))
  have hpevl : ∀ᶠ z : X in 𝓝 (0,b), p₀ < z.2.2.val := hP.tendsto _ (Ioi_mem_nhds hlo)
  have hpevh : ∀ᶠ z : X in 𝓝 (0,b), z.2.2.val < p₁ := hP.tendsto _ (Iio_mem_nhds hhi)
  have haev' : ∀ᶠ z : X in 𝓝 (0,b), |z.1| < 1 := continuous_fst.abs.tendsto _ (Iio_mem_nhds (by norm_num))
  have hlim' : Tendsto (fun z => ∫ x, F z x ∂C.vol) (𝓝 (0,b)) (𝓝 (∫ _ : V, (0:ℝ) ∂C.vol)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => (2*Real.exp 1)^p₁*(radialMomentIntegrand f a₀ p₀ x+radialMomentIntegrand f a₀ p₁ x))
    · exact Eventually.of_forall (fun z => (((pt_continuous_wt z.2.1).aestronglyMeasurable.smul
        ((C.th_aesm_thetaRaw z.1 hf).sub hf)).norm.aemeasurable.pow_const z.2.2.val).aestronglyMeasurable)
    · filter_upwards [haev,hpevl,hpevh,haev'] with z hz hpl hph ha
      exact Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact thetaRaw_sub_radial_bound f z.1 z.2.1 z.2.2.val a₀ p₀ p₁ ha.le hp₀.le ⟨hpl.le,hph.le⟩ hz.le x)
    · exact (h₀.add h₁).const_mul _
    · apply Eventually.of_forall
      intro x
      have hc : Continuous fun z : X => F z x := by
        apply Continuous.rpow
        · change Continuous fun z : X => ‖wt z.2.1 x • (thetaRaw z.1 f x-f x)‖
          unfold thetaRaw wt
          fun_prop
        · exact hP
        · exact fun z => Or.inr z.2.2.property
      have hzero : F (0,b) x = 0 := by
        simp only [F,thetaRaw,zero_mul,neg_zero,Real.exp_zero,Complex.ofReal_one,one_smul,sub_self,smul_zero,norm_zero,
          Real.zero_rpow b.2.property.ne']
      simpa only [hzero] using hc.tendsto (0,b)
  have hlim : Tendsto (fun z => ∫ x, F z x ∂C.vol) (𝓝 (0,b)) (𝓝 0) := by simpa only [integral_zero] using hlim'
  have hpow : Tendsto (fun z : X => (∫ x, F z x ∂C.vol)^z.2.2.val⁻¹) (𝓝 (0,b)) (𝓝 0) := by
    have he := (hP.inv₀ (fun z => z.2.2.property.ne')).tendsto ((0,b) : X)
    have ht := hlim.rpow he (Or.inr (inv_pos.mpr b.2.property))
    change Tendsto (fun z : X => (∫ x, F z x ∂C.vol)^z.2.2.val⁻¹) (𝓝 (0,b)) (𝓝 (0^b.2.val⁻¹)) at ht
    rwa [Real.zero_rpow (inv_pos.mpr b.2.property).ne'] at ht
  refine hpow.congr' (Eventually.of_forall fun z => ?_)
  exact (C.testWeightedNorm_eq_of_aestronglyMeasurable ((C.th_aesm_thetaRaw z.1 hf).sub hf) z.2).symm

theorem tendsto_thetaRaw_sub_weightedNorm_open {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (b : ℝ × Ioi (0:ℝ))
    (hb : (b.1*b.2.val,b.2.val) ∈ U)
    (hmem : ∀ w ∈ U, 0 < w.2 → MemLp (fun x => wt (w.1/w.2) x • f x) (ENNReal.ofReal w.2) C.vol) :
    Tendsto (fun z : ℝ × (ℝ × Ioi (0:ℝ)) => C.testWeightedNorm (thetaRaw z.1 f - f) z.2) (𝓝 (0,b)) (𝓝 0) := by
  obtain ⟨a₀,p₀,p₁,hp₀,hlo,hhi,ha₀,h₀,h₁⟩ := C.exists_radialMoments_open hU b hb hmem
  exact C.tendsto_thetaRaw_sub_weightedNorm hf b hp₀ hlo hhi ha₀ h₀ h₁

end Bost.Lafforgue.Chart
