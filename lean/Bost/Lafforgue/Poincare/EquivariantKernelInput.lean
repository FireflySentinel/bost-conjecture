module

public import Bost.Lafforgue.Poincare.EquivariantKernelOperator

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem unfrm_norm_on_ball (k : ℕ) (R : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : V → Lam V) (z : V),
    ‖z‖ ≤ R → ‖C.unfrm f k z‖ ≤ M * ‖f z‖ := by
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn
    (C.sch_continuous_frame.continuousOn : ContinuousOn (fun z : V => (C.frame z : V →L[ℝ] V)) (Metric.closedBall 0 R))
  obtain ⟨c,hc,hcb⟩ := exists_toFib_symm_bound (V := V) k
  refine ⟨c * |D|^k, by positivity, fun f z hz => ?_⟩
  by_cases hk : k < Module.finrank ℝ V + 1
  · rw [C.unfrm_apply_of_lt f hk]
    have hF := (hD z (mem_closedBall_zero_iff.2 hz)).trans (le_abs_self _)
    calc _ ≤ ‖(toFib V k).symm (WithLp.ofLp (f z) ⟨k,hk⟩)‖ * ‖(C.frame z : V →L[ℝ] V)‖^Fintype.card (Fin k) :=
          ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _
      _ ≤ (c * ‖f z‖) * |D|^k := by
        rw [Fintype.card_fin]
        gcongr
        exact (hcb _).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) hc)
      _ = _ := by ring
  · rw [C.unfrm_apply_of_not_lt f hk,norm_zero]
    positivity

theorem aesm_unfrm {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol) (k : ℕ) :
    AEStronglyMeasurable (C.unfrm f k) C.vol :=
  (C.sch_sm_unfrm hf.stronglyMeasurable_mk k).aestronglyMeasurable.congr
    (show C.unfrm (hf.mk f) k =ᵐ[C.vol] C.unfrm f k from
      (C.sch_unfrm_congr hf.ae_eq_mk).mono fun _ hz => (hz k).symm)

theorem integrableOn_unfrm_ball {f : V → Lam V} (hf : LocallyIntegrable f C.vol) (k : ℕ) (R : ℝ) :
    IntegrableOn (C.unfrm f k) (Metric.closedBall (0 : V) R) C.vol := by
  obtain ⟨M,hM,hMb⟩ := C.unfrm_norm_on_ball k R
  have hi := hf.integrableOn_isCompact (isCompact_closedBall (0 : V) R)
  refine (hi.norm.const_mul M).mono' (C.aesm_unfrm hf.aestronglyMeasurable k).restrict ?_
  rw [ae_restrict_iff' measurableSet_closedBall]
  exact .of_forall fun z hz => hMb f z (mem_closedBall_zero_iff.1 hz)

theorem unfrm_integral_norm_bound {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (k : ℕ) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : C.wLp s p,
      ∫ z in Metric.closedBall (0 : V) R, ‖C.unfrm (f : C.Amb) k z‖ ∂volume ≤ M * ‖f‖ := by
  obtain ⟨D,hD,hDb⟩ := C.unfrm_norm_on_ball k R
  obtain ⟨L,hL,hLb⟩ := C.local_integral_norm_bound {(s,p)} isCompact_singleton
    (fun z hz' => by rw [Set.mem_singleton_iff.1 hz']; exact hz) 0 R
  refine ⟨D*L, by positivity, fun f => ?_⟩
  have hf := C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 f.2
  have hi := hf.integrableOn_isCompact (isCompact_closedBall (0 : V) R)
  have hu := C.integrableOn_unfrm_ball hf k R
  have he : {z : V | C.dist 0 z ≤ R} = Metric.closedBall (0 : V) R := by
    ext _
    simp [C.dist_zero_left]
  calc _ ≤ ∫ z in Metric.closedBall (0 : V) R, ‖C.unfrm (f : C.Amb) k z‖ ∂C.vol :=
      integral_mono_measure (Measure.restrict_mono_measure C.volume_le_vol _) (.of_forall fun _ => norm_nonneg _) hu.norm
    _ ≤ ∫ z in Metric.closedBall (0 : V) R, D * ‖(f : C.Amb) z‖ ∂C.vol := by
      apply integral_mono_ae hu.norm (hi.norm.const_mul D)
      change ∀ᵐ z ∂C.vol.restrict (Metric.closedBall (0 : V) R), ‖C.unfrm (f : C.Amb) k z‖ ≤ D * ‖(f : C.Amb) z‖
      rw [ae_restrict_iff' measurableSet_closedBall]
      exact .of_forall fun z hz => hDb _ z (mem_closedBall_zero_iff.1 hz)
    _ = D * ∫ z in Metric.closedBall (0 : V) R, ‖(f : C.Amb) z‖ ∂C.vol := integral_const_mul _ _
    _ ≤ D * (L * ‖f‖) := by
      apply mul_le_mul_of_nonneg_left _ hD
      rw [C.norm_wLp s p f, ← he]
      exact hLb (s,p) rfl (f : C.Amb) f.2 0 (by simp)
    _ = _ := by ring

abbrev Ball (V : Type) [NormedAddCommGroup V] (R : ℝ) := Metric.closedBall (0 : V) R

noncomputable def ballMeasure (R : ℝ) : Measure (Ball V R) := (volume : Measure V).comap Subtype.val

theorem unfrm_ball_memLp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (k : ℕ) (R : ℝ) (f : C.wLp s p) :
    MemLp (fun z : Ball V R => C.unfrm (f : C.Amb) k z) 1 (ballMeasure R) := by
  rw [memLp_one_iff_integrable]
  exact (integrableOn_iff_comap_subtypeVal measurableSet_closedBall).1
    ((C.integrableOn_unfrm_ball (C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 f.2) k R).mono_measure C.volume_le_vol)

theorem ae_ball_of_vol (R : ℝ) {P : V → Prop} (hP : ∀ᵐ z ∂C.vol, P z) :
    ∀ᵐ z : Ball V R ∂ballMeasure R, P z :=
  (ae_restrict_iff_subtype (μ := (volume : Measure V)) (s := Metric.closedBall (0 : V) R) measurableSet_closedBall).1
    (ae_mono Measure.restrict_le_self (ae_mono C.volume_le_vol hP))

noncomputable def unfrmBallLin {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (k : ℕ) (R : ℝ) :
    C.wLp s p →ₗ[ℂ] (Ball V R →₁[ballMeasure R] Alt V k) where
  toFun f := (C.unfrm_ball_memLp hz k R f).toLp _
  map_add' f g := by
    apply Lp.ext
    have ha : ∀ᵐ z ∂C.vol, C.unfrm (↑(f+g) : C.Amb) k z = C.unfrm (f : C.Amb) k z + C.unfrm (g : C.Amb) k z := by
      rw [Submodule.coe_add]
      filter_upwards [C.sch_unfrm_congr (AEEqFun.coeFn_add (f : C.Amb) (g : C.Amb))] with z hz
      rw [hz k,C.pt_unfrm_add]
      rfl
    filter_upwards [C.ae_ball_of_vol R ha, (C.unfrm_ball_memLp hz k R (f+g)).coeFn_toLp,
      (C.unfrm_ball_memLp hz k R f).coeFn_toLp,(C.unfrm_ball_memLp hz k R g).coeFn_toLp,
      Lp.coeFn_add ((C.unfrm_ball_memLp hz k R f).toLp _) ((C.unfrm_ball_memLp hz k R g).toLp _)] with z ha hfg hf hg hsum
    rw [hsum,hfg,Pi.add_apply,hf,hg,ha]
  map_smul' c f := by
    apply Lp.ext
    have ha : ∀ᵐ z ∂C.vol, C.unfrm (↑(c • f) : C.Amb) k z = c • C.unfrm (f : C.Amb) k z := by
      rw [Submodule.coe_smul]
      filter_upwards [C.sch_unfrm_congr (AEEqFun.coeFn_smul c (f : C.Amb))] with z hz
      rw [hz k,C.pt_unfrm_smul]
      rfl
    filter_upwards [C.ae_ball_of_vol R ha,(C.unfrm_ball_memLp hz k R (c • f)).coeFn_toLp,
      (C.unfrm_ball_memLp hz k R f).coeFn_toLp,Lp.coeFn_smul c ((C.unfrm_ball_memLp hz k R f).toLp _)] with z ha hcf hf hsmul
    rw [RingHom.id_apply,hsmul,hcf,Pi.smul_apply,hf,ha]

noncomputable def unfrmBallOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (k : ℕ) (R : ℝ) :
    C.wLp s p →L[ℂ] (Ball V R →₁[ballMeasure R] Alt V k) :=
  (C.unfrmBallLin hz k R).mkContinuousOfExistsBound (by
    obtain ⟨M,hM,hMb⟩ := C.unfrm_integral_norm_bound hz k R
    refine ⟨M,fun f => ?_⟩
    rw [L1.norm_eq_integral_norm]
    change (∫ z : Ball V R, ‖((C.unfrm_ball_memLp hz k R f).toLp _) z‖ ∂ballMeasure R) ≤ M * ‖f‖
    rw [integral_congr_ae ((C.unfrm_ball_memLp hz k R f).coeFn_toLp.mono fun z h => congrArg norm h)]
    rw [ballMeasure, integral_subtype_comap (μ := (volume : Measure V)) (s := Metric.closedBall (0 : V) R) measurableSet_closedBall (fun z => ‖C.unfrm (f : C.Amb) k z‖)]
    exact hMb f)

theorem unfrmBallOp_ae {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (k : ℕ) (R : ℝ) (f : C.wLp s p) :
    C.unfrmBallOp hz k R f =ᵐ[ballMeasure R] fun z : Ball V R => C.unfrm (f : C.Amb) k z :=
  (C.unfrm_ball_memLp hz k R f).coeFn_toLp

end Chart

end Bost.Lafforgue
