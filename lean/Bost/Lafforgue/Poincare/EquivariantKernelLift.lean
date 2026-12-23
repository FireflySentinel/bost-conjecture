module

public import Bost.Lafforgue.Poincare.EquivariantKernelInput

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

section L1Lift

variable {T Z E : Type*} [MeasurableSpace T] [MeasurableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (ν : Measure T) [IsFiniteMeasure ν] (μ : Measure Z) [SFinite μ]

omit [NormedSpace ℂ E] in
theorem L1lift_memLp (f : Z →₁[μ] E) : MemLp (fun q : T × Z => f q.2) 1 (ν.prod μ) :=
  memLp_one_iff_integrable.2 ((L1.integrable_coeFn f).comp_snd ν)

noncomputable def L1liftLin : (Z →₁[μ] E) →ₗ[ℂ] (T × Z →₁[ν.prod μ] E) where
  toFun f := (L1lift_memLp ν μ f).toLp _
  map_add' f g := by
    apply Lp.ext
    have ha := Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ) |>.ae_eq_comp (Lp.coeFn_add f g)
    filter_upwards [ha,(L1lift_memLp ν μ (f+g)).coeFn_toLp,(L1lift_memLp ν μ f).coeFn_toLp,
      (L1lift_memLp ν μ g).coeFn_toLp,Lp.coeFn_add ((L1lift_memLp ν μ f).toLp _) ((L1lift_memLp ν μ g).toLp _)] with q ha hfg hf hg hsum
    rw [hsum,hfg,Pi.add_apply,hf,hg]
    exact ha
  map_smul' c f := by
    apply Lp.ext
    have ha := Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ) |>.ae_eq_comp (Lp.coeFn_smul c f)
    filter_upwards [ha,(L1lift_memLp ν μ (c • f)).coeFn_toLp,(L1lift_memLp ν μ f).coeFn_toLp,
      Lp.coeFn_smul c ((L1lift_memLp ν μ f).toLp _)] with q ha hcf hf hsmul
    rw [RingHom.id_apply,hsmul,hcf,Pi.smul_apply,hf]
    exact ha

noncomputable def L1liftOp : (Z →₁[μ] E) →L[ℂ] (T × Z →₁[ν.prod μ] E) :=
  (L1liftLin ν μ).mkContinuousOfExistsBound (by
    refine ⟨ν.real univ, fun f => ?_⟩
    rw [L1.norm_eq_integral_norm]
    change (∫ q, ‖((L1lift_memLp ν μ f).toLp _) q‖ ∂(ν.prod μ)) ≤ _
    rw [integral_congr_ae ((L1lift_memLp ν μ f).coeFn_toLp.mono fun q h => congrArg norm h),
      integral_prod _ ((L1.integrable_coeFn f).comp_snd ν).norm]
    change (∫ _ : T, ∫ y : Z, ‖f y‖ ∂μ ∂ν) ≤ _
    rw [integral_const,smul_eq_mul,L1.norm_eq_integral_norm])

theorem L1liftOp_ae (f : Z →₁[μ] E) : L1liftOp ν μ f =ᵐ[ν.prod μ] fun q : T × Z => f q.2 :=
  (L1lift_memLp ν μ f).coeFn_toLp

end L1Lift

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def timeMeasure (b : ℝ) : Measure (Icc (0:ℝ) b) :=
  ((volume : Measure ℝ).restrict (Ioc 0 b)).comap Subtype.val

noncomputable instance timeMeasure_finite (b : ℝ) : IsFiniteMeasure (timeMeasure b) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  unfold timeMeasure
  infer_instance

noncomputable instance ballMeasure_finite (R : ℝ) : IsFiniteMeasure (ballMeasure (V := V) R) := by
  constructor
  rw [ballMeasure, comap_subtype_coe_apply measurableSet_closedBall, Set.image_univ, Subtype.range_coe]
  exact (isCompact_closedBall (0 : V) R).measure_lt_top

instance ball_compactSpace (R : ℝ) : CompactSpace (Ball V R) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)

instance interval_compactSpace (b : ℝ) : CompactSpace (Icc (0:ℝ) b) := isCompact_iff_compactSpace.1 isCompact_Icc

noncomputable def avgKernelRestrict (k : ℕ) (R b : ℝ) :
    (Ball V R × Ball V R) × (Icc (0:ℝ) b × Ball V (R+Real.sqrt 2)) → Alt V (k+1) →L[ℂ] Alt V k :=
  fun q => C.avgKernelCLM k q.1.1 q.1.2 q.2.1 q.2.2

theorem avgKernelRestrict_continuous (k : ℕ) (R b : ℝ) (hb : b < 1) :
    Continuous (C.avgKernelRestrict k R b) := by
  let X := (Ball V R × Ball V R) × (Icc (0:ℝ) b × Ball V (R+Real.sqrt 2))
  have hc : Continuous (fun q : X => ((q.1.1 : V),(q.1.2 : V),q.2.1,(q.2.2 : V))) :=
     (continuous_subtype_val.comp continuous_fst.fst).prodMk
    ((continuous_subtype_val.comp continuous_fst.snd).prodMk (continuous_snd.fst.prodMk
      (continuous_subtype_val.comp continuous_snd.snd)))
  exact (C.avgKernelCLM_continuous k b hb).comp hc

noncomputable def avgCutOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (k : ℕ) (R b : ℝ) (hb : b < 1) :
    C.wLp s p →L[ℂ] ((Ball V R × Ball V R) →ᵇ Alt V k) :=
  (kernelOp (C.avgKernelRestrict k R b) (C.avgKernelRestrict_continuous k R b hb)
    ((timeMeasure b).prod (ballMeasure (R+Real.sqrt 2)))).comp
    ((L1liftOp (timeMeasure b) (ballMeasure (R+Real.sqrt 2))).comp (C.unfrmBallOp hz (k+1) (R+Real.sqrt 2)))

theorem avgCutOp_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (k : ℕ) (R b : ℝ) (hb : b < 1) :
    IsCompactOperator (C.avgCutOp hz k R b hb) := by
  let := finiteDimensional_alt (V := V) k
  unfold avgCutOp
  exact (kernelOp_compact (C.avgKernelRestrict k R b) (C.avgKernelRestrict_continuous k R b hb)
    ((timeMeasure b).prod (ballMeasure (R+Real.sqrt 2)))).comp_clm _

theorem avgCutOp_integral {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (k : ℕ) (R b : ℝ) (hb : b < 1)
    (f : C.wLp s p) (x y : Ball V R) :
    C.avgCutOp hz k R b hb f (x,y) = ∫ q : Icc (0:ℝ) b × Ball V (R+Real.sqrt 2),
      C.avgKernel k x y q.1 q.2 (C.unfrm (f : C.Amb) (k+1) q.2) ∂((timeMeasure b).prod (ballMeasure (R+Real.sqrt 2))) := by
  change kernelOp (C.avgKernelRestrict k R b) (C.avgKernelRestrict_continuous k R b hb)
    ((timeMeasure b).prod (ballMeasure (R+Real.sqrt 2))) (L1liftOp _ _ (C.unfrmBallOp hz (k+1) (R+Real.sqrt 2) f)) (x,y) = _
  rw [kernelOp_apply]
  apply integral_congr_ae
  have ha := (Measure.quasiMeasurePreserving_snd (μ := timeMeasure b) (ν := ballMeasure (R+Real.sqrt 2))).ae_eq_comp
    (C.unfrmBallOp_ae hz (k+1) (R+Real.sqrt 2) f)
  filter_upwards [ha,L1liftOp_ae (timeMeasure b) (ballMeasure (R+Real.sqrt 2)) (C.unfrmBallOp hz (k+1) (R+Real.sqrt 2) f)] with q ha hq
  change C.avgKernelCLM k x y q.1 q.2 _ = _
  simp only [Function.comp_apply] at ha
  rw [hq,ha,C.avgKernelCLM_apply]

theorem avgCutOp_integrable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (k : ℕ) (R b : ℝ) (hb : b < 1)
    (f : C.wLp s p) (x y : Ball V R) : Integrable (fun q : Icc (0:ℝ) b × Ball V (R+Real.sqrt 2) =>
      C.avgKernel k x y q.1 q.2 (C.unfrm (f : C.Amb) (k+1) q.2)) ((timeMeasure b).prod (ballMeasure (R+Real.sqrt 2))) := by
  have hi := kernel_integrable (C.avgKernelRestrict k R b) (C.avgKernelRestrict_continuous k R b hb)
    ((timeMeasure b).prod (ballMeasure (R+Real.sqrt 2)))
    (L1liftOp _ _ (C.unfrmBallOp hz (k+1) (R+Real.sqrt 2) f)) (x,y)
  apply hi.congr
  have ha := (Measure.quasiMeasurePreserving_snd (μ := timeMeasure b) (ν := ballMeasure (R+Real.sqrt 2))).ae_eq_comp
    (C.unfrmBallOp_ae hz (k+1) (R+Real.sqrt 2) f)
  filter_upwards [ha,L1liftOp_ae (timeMeasure b) (ballMeasure (R+Real.sqrt 2)) (C.unfrmBallOp hz (k+1) (R+Real.sqrt 2) f)] with q ha hq
  change C.avgKernelCLM k x y q.1 q.2 _ = _
  simp only [Function.comp_apply] at ha
  rw [hq,ha,C.avgKernelCLM_apply]

theorem avgCutOp_eq {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (k : ℕ) (R b : ℝ) (hb : b < 1)
    (f : C.wLp s p) (x y : Ball V R) :
    C.avgCutOp hz k R b hb f (x,y) = ∫ t in Ioc (0:ℝ) b, ∫ u, C.tauW x u • C.schG (C.unfrm (f : C.Amb)) k u t y ∂C.vol ∂volume := by
  rw [C.avgCutOp_integral hz k R b hb,integral_prod _ (C.avgCutOp_integrable hz k R b hb f x y)]
  have hsub : ((volume : Measure ℝ).restrict (Ioc 0 b)).restrict (Icc 0 b) = volume.restrict (Ioc 0 b) :=
    by rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_right.mpr Ioc_subset_Icc_self]
  calc _ = (∫ t : Icc (0:ℝ) b, ∫ z, C.avgKernel k x y t z (C.unfrm (f : C.Amb) (k+1) z) ∂volume ∂timeMeasure b) := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        change (∫ z : Ball V (R+Real.sqrt 2), C.avgKernel k x y t z (C.unfrm (f : C.Amb) (k+1) z) ∂ballMeasure (R+Real.sqrt 2)) =
          ∫ z, C.avgKernel k x y t z (C.unfrm (f : C.Amb) (k+1) z) ∂volume
        rw [ballMeasure, integral_subtype_comap (μ := (volume : Measure V)) (s := Metric.closedBall (0 : V) (R+Real.sqrt 2))
          measurableSet_closedBall (fun z => C.avgKernel k x y t z (C.unfrm (f : C.Amb) (k+1) z))]
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz'
        exact C.avgKernel_zero_outside k R x y z t (mem_closedBall_zero_iff.1 x.2) (mem_closedBall_zero_iff.1 y.2)
          (lt_of_not_ge fun h => hz' (mem_closedBall_zero_iff.2 h)) ⟨t.2.1,t.2.2.trans_lt hb⟩ _
    _ = ∫ t : Icc (0:ℝ) b, ∫ u, C.tauW x u • C.schG (C.unfrm (f : C.Amb)) k u t y ∂C.vol ∂timeMeasure b := by
      exact integral_congr_ae (.of_forall fun t => (C.avgKernel_integral k x y (t.2.2.trans_lt hb).ne (C.unfrm (f : C.Amb))).symm)
    _ = _ := by
      rw [timeMeasure,integral_subtype_comap (μ := (volume : Measure ℝ).restrict (Ioc 0 b)) (s := Icc (0:ℝ) b)
        measurableSet_Icc (fun t => ∫ u, C.tauW x u • C.schG (C.unfrm (f : C.Amb)) k u t y ∂C.vol),hsub]

end Chart

end Bost.Lafforgue
