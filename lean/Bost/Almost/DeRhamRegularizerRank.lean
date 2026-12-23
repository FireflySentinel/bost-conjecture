module

public import Bost.Almost.DeRhamRegularizerDerivative
public import Bost.Almost.DeRhamLocalCompactAll
public import Bost.Lafforgue.Poincare.EquivariantConvFinite

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

theorem wLp_ball_memLp_finite {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (R : ℝ) (f : C.wLp s p) :
    MemLp (fun z : Ball V R => (f : C.Amb) z) 1 (ballMeasure R) := by
  refine memLp_one_iff_integrable.2 ?_
  exact (integrableOn_iff_comap_subtypeVal measurableSet_closedBall).1
    (((C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2).integrableOn_isCompact (isCompact_closedBall _ _)).mono_measure C.volume_le_vol)

noncomputable def wLpBallLin_finite {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (R : ℝ) :
    C.wLp s p →ₗ[ℂ] (Ball V R →₁[ballMeasure R] Lam V) where
  toFun f := (C.wLp_ball_memLp_finite hpt R f).toLp _
  map_add' f g := by
    apply Lp.ext
    have ha := C.ae_ball_of_vol R (AEEqFun.coeFn_add (f : C.Amb) (g : C.Amb))
    filter_upwards [ha,(C.wLp_ball_memLp_finite hpt R (f+g)).coeFn_toLp,(C.wLp_ball_memLp_finite hpt R f).coeFn_toLp,
      (C.wLp_ball_memLp_finite hpt R g).coeFn_toLp,Lp.coeFn_add ((C.wLp_ball_memLp_finite hpt R f).toLp _) ((C.wLp_ball_memLp_finite hpt R g).toLp _)] with z ha hfg hf hg hsum
    rw [hsum,hfg,Pi.add_apply,hf,hg]
    exact ha
  map_smul' c f := by
    apply Lp.ext
    have ha := C.ae_ball_of_vol R (AEEqFun.coeFn_smul c (f : C.Amb))
    filter_upwards [ha,(C.wLp_ball_memLp_finite hpt R (c • f)).coeFn_toLp,(C.wLp_ball_memLp_finite hpt R f).coeFn_toLp,
      Lp.coeFn_smul c ((C.wLp_ball_memLp_finite hpt R f).toLp _)] with z ha hcf hf hsmul
    rw [RingHom.id_apply,hsmul,hcf,Pi.smul_apply,hf]
    exact ha

set_option backward.isDefEq.respectTransparency false in
noncomputable def wLpBallOp_finite {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (R : ℝ) :
    C.wLp s p →L[ℂ] (Ball V R →₁[ballMeasure R] Lam V) :=
  (C.wLpBallLin_finite hpt R).mkContinuousOfExistsBound (by
    obtain ⟨M,hM,hMb⟩ := C.local_integral_norm_bound_finite {(s,p)} isCompact_singleton
      (fun z hz' => by rw [Set.mem_singleton_iff.1 hz']; exact ⟨Fact.out,hpt⟩) 0 R
    refine ⟨M,fun f => ?_⟩
    rw [L1.norm_eq_integral_norm]
    change (∫ z : Ball V R, ‖((C.wLp_ball_memLp_finite hpt R f).toLp _) z‖ ∂ballMeasure R) ≤ M * ‖f‖
    rw [integral_congr_ae ((C.wLp_ball_memLp_finite hpt R f).coeFn_toLp.mono fun z h => congrArg norm h)]
    rw [ballMeasure, integral_subtype_comap (μ := (volume : Measure V)) (s := Metric.closedBall (0 : V) R) measurableSet_closedBall (fun z => ‖(f : C.Amb) z‖)]
    have hf := (C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2).integrableOn_isCompact (isCompact_closedBall (0:V) R)
    refine (integral_mono_measure (Measure.restrict_mono_measure C.volume_le_vol _) (.of_forall fun _ => norm_nonneg _) hf.norm).trans ?_
    have he : {z : V | C.dist 0 z ≤ R} = Metric.closedBall (0:V) R := by ext z; simp [C.dist_zero_left]
    rw [C.norm_wLp,← he]
    exact hMb (s,p) rfl (f : C.Amb) f.2 0 (by simp))

theorem wLpBallOp_finite_ae {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (R : ℝ) (f : C.wLp s p) :
    C.wLpBallOp_finite hpt R f =ᵐ[ballMeasure R] fun z : Ball V R => (f : C.Amb) z :=
  (C.wLp_ball_memLp_finite hpt R f).coeFn_toLp

theorem cutConv_kernelBall_integral_finite {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {m : V → ℝ} (_hm : Continuous m) {R : ℝ} (hm0 : ∀ x, R < ‖x‖ → m x = 0)
    (φ : ContDiffBump (0:V)) (f : C.wLp s p) (x : V) {R' : ℝ} (hR' : R+φ.rOut ≤ R') :
    ∫ z : Ball V R', C.cutConvKernel m φ (x,z) (C.wLpBallOp_finite hpt R' f z) ∂ballMeasure R' =
      C.cutConvRaw m φ (f : C.Amb) x := by
  have hf := C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2
  rw [integral_congr_ae ((C.wLpBallOp_finite_ae hpt R' f).mono fun z h => congrArg (C.cutConvKernel m φ (x,z)) h),
    ballMeasure,integral_subtype_comap (μ := (volume : Measure V)) (s := Metric.closedBall (0:V) R') measurableSet_closedBall (fun z => C.cutConvKernel m φ (x,z) ((f : C.Amb) z)),
    C.cutConvRaw_kernel_integral m φ hf]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hyn : R' < ‖y‖ := lt_of_not_ge fun h => hy (mem_closedBall_zero_iff.2 h)
  have hxy : (x,y) ∉ Metric.closedBall (0:V) R ×ˢ Metric.closedBall (0:V) (R+φ.rOut) :=
    fun h => hyn.not_ge ((mem_closedBall_zero_iff.1 h.2).trans hR')
  rw [C.cutConvKernel_zero_outside hm0 φ (x,y) hxy,zero_apply]


def ballExtendWeightedOp {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region t p) (R : ℝ) (hR : 0 < R) :
    (Ball V R →ᵇ Lam V) →L[ℂ] C.wLp s p :=
  (C.crossRestrict (s := t) (t := s) R).comp ((C.boundedWOp hz).comp (ballExtendOp R hR))

theorem ballExtendWeightedOp_amb {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region t p) (R : ℝ) (hR : 0 < R)
    (f : Ball V R →ᵇ Lam V) :
    (C.ballExtendWeightedOp (s := s) hz R hR f : C.Amb) = C.ambOf (ballExtendOp R hR f) := by
  let u := C.boundedWOp hz (ballExtendOp R hR f)
  let v := ballExtendOp R hR f
  have he : (u : C.Amb) = C.ambOf v := rfl
  have hv : ((u : C.Amb) : V → Lam V) =ᵐ[C.vol] v := by
    rw [he]
    exact C.pt_coe_ambOf v.continuous.aestronglyMeasurable
  apply AEEqFun.ext
  refine (C.crossRestrict_coe (t := s) R u).trans ?_
  refine (C.restrictRaw_congr_ae R hv).trans ?_
  refine (EventuallyEq.of_eq (funext fun x => ?_)).trans
    (C.pt_coe_ambOf v.continuous.aestronglyMeasurable).symm
  by_cases hx : ‖x‖ ≤ R
  · exact restrictRaw_in _ hx
  · rw [restrictRaw_out _ (lt_of_not_ge hx)]
    change 0 = ballExtendOp R hR f x
    rw [ballExtendOp_apply,ballCut_eq_zero (lt_of_not_ge hx).le,Complex.ofReal_zero,zero_smul]

set_option backward.isDefEq.respectTransparency false in
theorem cutConvOp_rankSum_approx_finite {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p ≠ ∞)
    {m : V → ℝ} (hm : Continuous m) {R : ℝ} (hR : 0 < R) (hm0 : ∀ x, R < ‖x‖ → m x = 0)
    (φ : ContDiffBump (0:V)) (P : C.wLp s p →L[ℂ] C.wLp s p)
    (hP : ∀ f, ((P f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw m φ (f : C.Amb))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : C.wLp s p →L[ℂ] C.wLp s p, IsRankSum F ∧ ‖P-F‖ < ε := by
  let R' := R+φ.rOut
  let A := Ball V (R+1)
  let Z := Ball V R'
  let : CompactSpace A := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  let L : Z × V → Lam V →L[ℂ] Lam V := fun q => C.cutConvKernel m φ (q.2,q.1)
  have hL : Continuous L := (C.cutConvKernel_continuous hm φ).comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  let K : A × Z → Lam V →L[ℂ] Lam V := fun q => L (q.2,q.1)
  have hK : Continuous K := hL.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  let I := C.wLpBallOp_finite (s := s) hpt R'
  let J := kernelOp K hK (ballMeasure R')
  let ht := C.exists_larger_region hp1 hpt
  let O := C.ballExtendWeightedOp (s := s) ht.choose_spec (R+1) (by positivity)
  have hEq : P = O.comp (J.comp I) := by
    apply ContinuousLinearMap.ext
    intro f
    apply Subtype.ext
    have hm' : Continuous (C.cutConvRaw m φ (f : C.Amb)) := C.cutConvRaw_continuous hm φ (C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2)
    have hAeq : (P f : C.Amb) = C.ambOf (C.cutConvRaw m φ (f : C.Amb)) :=
      AEEqFun.ext ((hP f).trans (C.pt_coe_ambOf hm'.aestronglyMeasurable).symm)
    rw [hAeq]
    change C.ambOf (C.cutConvRaw m φ (f : C.Amb)) = (O (J (I f)) : C.Amb)
    rw [show (O (J (I f)) : C.Amb) = _ from C.ballExtendWeightedOp_amb _ _ _ _]
    congr 1
    funext x
    rw [ballExtendOp_apply]
    have hj (z : A) : J (I f) z = C.cutConvRaw m φ (f : C.Amb) z := C.cutConv_kernelBall_integral_finite hpt hm hm0 φ f z le_rfl
    rw [hj]
    by_cases hx : ‖x‖ ≤ R
    · rw [ballCut_eq_one (by linarith : ‖x‖ ≤ R+1-1),Complex.ofReal_one,one_smul,ballRetract_apply_inside (by positivity) x (by linarith)]
    · rw [C.cutConvRaw_zero_cutoff hm0 φ _ _ (lt_of_not_ge hx)]
      by_cases hx' : ‖x‖ ≤ R+1
      · rw [ballRetract_apply_inside (by positivity) x hx',C.cutConvRaw_zero_cutoff hm0 φ _ _ (lt_of_not_ge hx),smul_zero]
      · rw [ballCut_eq_zero (lt_of_not_ge hx').le,Complex.ofReal_zero,zero_smul]
  let δ := ε/((‖O‖+1)*(‖I‖+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨J',hJ',hJnorm⟩ := kernelOp_rankSum_approx A (isCompact_closedBall _ _) L hL (ballMeasure R') δ hδ
  refine ⟨O.comp (J'.comp I),hJ'.comp O I,?_⟩
  have he : P-O.comp (J'.comp I) = O.comp ((J-J').comp I) := by
    rw [hEq]
    apply ContinuousLinearMap.ext
    intro x
    change O (J (I x))-O (J' (I x)) = O (J (I x)-J' (I x))
    rw [map_sub]
  rw [he]
  have hJnorm' : ‖J-J'‖ < δ := hJnorm
  calc _ ≤ ‖O‖*‖(J-J').comp I‖ := opNorm_comp_le _ _
    _ ≤ ‖O‖*(‖J-J'‖*‖I‖) := mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg O)
    _ ≤ ‖O‖*(δ*‖I‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJnorm'.le (norm_nonneg I)) (norm_nonneg O)
    _ < ε := by
      dsimp [δ]
      rw [div_mul_eq_mul_div,← mul_div_assoc,← mul_assoc,div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg O,norm_nonneg I,mul_nonneg (norm_nonneg O) (norm_nonneg I)]

end Bost.Lafforgue.Chart
