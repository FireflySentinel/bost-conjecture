module

public import Bost.LocallyCompact.HaarPathRegularTest
public import Bost.LocallyCompact.HaarApproximateIdentity
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Bost.Analytic
open scoped Topology ENNReal BoundedContinuousFunction Uniformity

namespace Bost.LocallyCompact

theorem ae_eq_zero_of_boundedContinuousTests {S D : Type*}
    [TopologicalSpace S] [HasOuterApproxClosed S] [MeasurableSpace S] [BorelSpace S]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] {μ : Measure S}
    {f : S → D} (hf : Integrable f μ) (hφ : ∀ φ : S →ᵇ ℝ, (∫ s, φ s • f s ∂μ) = 0) :
    f =ᵐ[μ] 0 := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf (integrable_zero _ _ _) fun E hE _ => ?_
  simp only [Pi.zero_apply,integral_zero]
  obtain ⟨L,_,hL⟩ := exists_dual_vector'' ℝ (∫ s in E, f s ∂μ)
  let g := fun s => L (f s)
  have hg : Integrable g μ := L.integrable_comp hf
  let p := μ.withDensity (fun s => ENNReal.ofReal (g s))
  let n := μ.withDensity (fun s => ENNReal.ofReal (-g s))
  let : IsFiniteMeasure p := isFiniteMeasure_withDensity_ofReal hg.2
  let : IsFiniteMeasure n := isFiniteMeasure_withDensity_ofReal hg.neg.2
  have hpos : Integrable (fun s => max (g s) 0) μ := hg.pos_part
  have hneg : Integrable (fun s => max (-g s) 0) μ := hg.neg_part
  have hzero (φ : S →ᵇ ℝ) : (∫ s, φ s*g s ∂μ) = 0 := by
    have hI : Integrable (fun s => φ s • f s) μ := by
      refine (hf.norm.const_mul ‖φ‖).mono' (φ.continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
      exact ae_of_all _ fun s => (norm_smul (φ s) (f s)).trans_le
        (mul_le_mul_of_nonneg_right (BoundedContinuousFunction.norm_coe_le_norm φ s) (norm_nonneg _))
    calc
      (∫ s, φ s*g s ∂μ) = ∫ s, L (φ s • f s) ∂μ := by simp [g,smul_eq_mul]
      _ = L (∫ s, φ s • f s ∂μ) := L.integral_comp_comm hI
      _ = 0 := by rw [hφ,map_zero]
  have hp_meas : AEMeasurable (fun s => ENNReal.ofReal (g s)) μ := hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hn_meas : AEMeasurable (fun s => ENNReal.ofReal (-g s)) μ := hg.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hdiff (s : S) : max (g s) 0-max (-g s) 0 = g s := by
    by_cases hs : 0 ≤ g s
    · simp [max_eq_left hs,max_eq_right (neg_nonpos.mpr hs)]
    · simp [max_eq_right (le_of_not_ge hs),max_eq_left (neg_nonneg.mpr (le_of_not_ge hs))]
  have hmeq : p = n := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    dsimp only [p,n]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hp_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul₀ hn_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal',smul_eq_mul]
    have hmul (q : S → ℝ) (hq : Integrable q μ) : Integrable (fun s => q s*φ s) μ := by
      refine (hq.norm.mul_const ‖φ‖).mono' (hq.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable) ?_
      exact ae_of_all _ fun s => (norm_mul (q s) (φ s)).le.trans
        (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm φ s) (norm_nonneg _))
    apply sub_eq_zero.mp
    rw [← integral_sub (hmul _ hpos) (hmul _ hneg)]
    refine (integral_congr_ae (ae_of_all _ fun s => ?_)).trans (hzero φ)
    change max (g s) 0*φ s-max (-g s) 0*φ s = φ s*g s
    rw [← sub_mul,hdiff,mul_comm]
  have hset_n : n E = ENNReal.ofReal (∫ x in E, max (-g x) 0 ∂μ) := by
    dsimp only [n]
    rw [withDensity_apply _ hE,ofReal_integral_eq_lintegral_ofReal hneg.integrableOn (ae_of_all _ fun _ => le_max_right _ _)]
    apply lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact (max_eq_left (show (0:ℝ≥0∞) ≤ ENNReal.ofReal (-g x) from bot_le)).symm
  have hset_p : p E = ENNReal.ofReal (∫ x in E, max (g x) 0 ∂μ) := by
    dsimp only [p]
    rw [withDensity_apply _ hE,ofReal_integral_eq_lintegral_ofReal hpos.integrableOn (ae_of_all _ fun _ => le_max_right _ _)]
    apply lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact (max_eq_left (show (0:ℝ≥0∞) ≤ ENNReal.ofReal (g x) from bot_le)).symm
  have he : (∫ x in E, max (g x) 0 ∂μ) = ∫ x in E, max (-g x) 0 ∂μ :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ => le_max_right _ _))
      (integral_nonneg (fun _ => le_max_right _ _))).mp (hset_p.symm.trans ((congrArg (fun m : Measure S => m E) hmeq).trans hset_n))
  have hgE : ∫ s in E, g s ∂μ = 0 := by
    rw [← sub_eq_zero.mpr he,← integral_sub hpos.integrableOn hneg.integrableOn]
    exact integral_congr_ae (ae_of_all _ fun s => (hdiff s).symm)
  have hh : ‖∫ s in E, f s ∂μ‖ = 0 :=
    hL.symm.trans ((L.integral_comp_comm hf.integrableOn).symm.trans hgE)
  exact norm_eq_zero.mp hh

section Approximation

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NormedRing A] [NormedAlgebra 𝕜 A] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [SFinite μ]
    [HasOuterApproxClosed G]

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [SFinite μ] [HasOuterApproxClosed G] in
private theorem boundedContinuous_rightAverage_bound (φ : G →ᵇ ℝ) (q : G → ℝ)
    (hq : Integrable q μ) (hqn : ∀ t, 0 ≤ q t) (hq1 : (∫ t, q t ∂μ) = 1) (g : G) :
    ‖∫ h, φ (g*h)*q h ∂μ‖ ≤ ‖φ‖ := by
  have hφ : Continuous (fun h => φ (g*h)) := φ.continuous.comp (continuous_const.mul continuous_id)
  have hi : Integrable (fun h => φ (g*h)*q h) μ :=
    (hq.norm.const_mul ‖φ‖).mono' (hφ.aestronglyMeasurable.mul hq.aestronglyMeasurable)
      (ae_of_all _ fun h => (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right
        (BoundedContinuousFunction.norm_coe_le_norm φ _) (norm_nonneg _)))
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm (hq.const_mul ‖φ‖) (fun h => ?_)).trans_eq ?_)
  · rw [norm_mul,Real.norm_of_nonneg (hqn h)]
    exact mul_le_mul_of_nonneg_right (BoundedContinuousFunction.norm_coe_le_norm φ _) (hqn h)
  · rw [integral_const_mul,hq1,mul_one]

theorem pathRegularCovariant_integrated_injective (hα : ∀ g, α g (1:A) = 1) :
    Function.Injective ((pathRegularCovariant α μ).integratedHaarAlgHom μ) := by
  open scoped Uniformity in
  have hmetric : TopologicalSpace.PseudoMetrizableSpace G := by
    let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
    let : (𝓤 G).IsCountablyGenerated := by rw [uniformity_eq_comap_nhds_one']; infer_instance
    exact UniformSpace.pseudoMetrizableSpace
  let : TopologicalSpace.PseudoMetrizableSpace G := hmetric
  let : PseudoMetricSpace G := TopologicalSpace.pseudoMetrizableSpacePseudoMetric G
  classical
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have htδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose q hqK hqS hq₀ hq₁ using (fun n => exists_haarProbabilityDensity μ
    (Metric.isOpen_ball (x := (1:G)) (ε := δ n)) (Metric.mem_ball_self (hδ n)))
  have hqI (n : ℕ) : Integrable (q n) μ := (q n).continuous.integrable_of_hasCompactSupport (hqK n)
  have hqzero (n : ℕ) (h : G) (hh : h ∉ Metric.ball (1:G) (δ n)) : q n h = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hq => hh (hqS n hq))
  apply HaarCrossedProduct.ext
  refine (ae_eq_zero_of_boundedContinuousTests f.integrable (fun φ => ?_)).trans HaarCrossedProduct.coe_zero.symm
  let I := fun (n : ℕ) (g : G) => ∫ h, φ (g*h)*q n h ∂μ
  have hzero (n : ℕ) : (∫ g, I n g • f g ∂μ) = 0 := by
    rw [← pathRegularTest_integrated_scalar α μ φ f (q n) (hqI n) hα,hf]
    simp
  have hI (n : ℕ) : AEStronglyMeasurable (I n) μ := by
    have hc : Continuous (fun z : G × G => φ (z.1*z.2)*q n z.2) :=
      (φ.continuous.comp (continuous_fst.mul continuous_snd)).mul ((q n).continuous.comp continuous_snd)
    exact (hc.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
  have hlim (g : G) : Tendsto (fun n => I n g) atTop (𝓝 (φ g)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont : ContinuousAt (fun h : G => φ (g*h)) 1 :=
      (φ.continuous.comp (continuous_const.mul continuous_id)).continuousAt
    obtain ⟨d,hd,hball⟩ := Metric.continuousAt_iff.mp hcont (ε/2) (by positivity)
    filter_upwards [(tendsto_order.mp htδ).2 d hd] with n hn
    let J := fun h : G => (φ (g*h)-φ g)*q n h
    have hdom (h : G) : ‖J h‖ ≤ (ε/2)*q n h := by
      by_cases hh : h ∈ Metric.ball (1:G) (δ n)
      · have h' := hball (Metric.mem_ball.mp hh |>.trans hn)
        rw [mul_one,Real.dist_eq] at h'
        change ‖(φ (g*h)-φ g)*q n h‖ ≤ _
        rw [norm_mul,Real.norm_of_nonneg (hq₀ n h),Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right h'.le (hq₀ n h)
      · change ‖(φ (g*h)-φ g)*q n h‖ ≤ _
        rw [hqzero n h hh,mul_zero,norm_zero,mul_zero]
    have hc : Continuous J := ((φ.continuous.comp (continuous_const.mul continuous_id)).sub continuous_const).mul (q n).continuous
    have hJ : Integrable J μ := ((hqI n).const_mul (ε/2)).mono' hc.aestronglyMeasurable (ae_of_all _ hdom)
    have hs : ∫ h, J h ∂μ = I n g-φ g := by
      simp only [J,sub_mul]
      have hI' : Integrable (fun h => φ (g*h)*q n h) μ := by
        convert hJ.add ((hqI n).const_mul (φ g)) using 1
        funext h
        simp only [J,Pi.add_apply]
        ring
      rw [integral_sub hI' ((hqI n).const_mul (φ g)),integral_const_mul,hq₁ n,mul_one]
    rw [Real.dist_eq,← hs]
    have hle := (norm_integral_le_integral_norm J).trans (integral_mono hJ.norm ((hqI n).const_mul (ε/2)) hdom)
    rw [integral_const_mul,hq₁ n,mul_one] at hle
    exact hle.trans_lt (by linarith)
  have hb (n : ℕ) : ∀ᵐ g ∂μ, ‖I n g • f g‖ ≤ ‖φ‖*‖f g‖ :=
    ae_of_all _ fun g => (norm_smul (I n g) (f g)).trans_le
      (mul_le_mul_of_nonneg_right (boundedContinuous_rightAverage_bound μ φ (q n) (hqI n) (hq₀ n) (hq₁ n) g) (norm_nonneg _))
  have hm (n : ℕ) : AEStronglyMeasurable (fun g => I n g • f g) μ :=
    (hI n).smul f.integrable.aestronglyMeasurable
  have hi := tendsto_integral_of_dominated_convergence (fun g => ‖φ‖*‖f g‖)
    hm (f.integrable.norm.const_mul ‖φ‖) hb (ae_of_all _ fun g => (hlim g).smul tendsto_const_nhds)
  have hh : (fun n => ∫ g, I n g • f g ∂μ) = fun _ => 0 := funext hzero
  exact (tendsto_nhds_unique (by simpa only [hh] using tendsto_const_nhds) hi).symm

end Approximation

end Bost.LocallyCompact
