module

public import Bost.Lafforgue.Poincare.EquivariantKernelIntegral
public import Bost.Lafforgue.Poincare.EquivariantKernelInput
public import Bost.Lafforgue.Poincare.EquivariantNearRadial

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem wLp_ball_memLp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ) (f : C.wLp s p) :
    MemLp (fun z : Ball V R => (f : C.Amb) z) 1 (ballMeasure R) := by
  rw [memLp_one_iff_integrable]
  exact (integrableOn_iff_comap_subtypeVal measurableSet_closedBall).1
    (((C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 f.2).integrableOn_isCompact (isCompact_closedBall _ _)).mono_measure C.volume_le_vol)

noncomputable def wLpBallLin {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ) :
    C.wLp s p →ₗ[ℂ] (Ball V R →₁[ballMeasure R] Lam V) where
  toFun f := (C.wLp_ball_memLp hz R f).toLp _
  map_add' f g := by
    apply Lp.ext
    have ha := C.ae_ball_of_vol R (AEEqFun.coeFn_add (f : C.Amb) (g : C.Amb))
    filter_upwards [ha,(C.wLp_ball_memLp hz R (f+g)).coeFn_toLp,(C.wLp_ball_memLp hz R f).coeFn_toLp,
      (C.wLp_ball_memLp hz R g).coeFn_toLp,Lp.coeFn_add ((C.wLp_ball_memLp hz R f).toLp _) ((C.wLp_ball_memLp hz R g).toLp _)] with z ha hfg hf hg hsum
    rw [hsum,hfg,Pi.add_apply,hf,hg]
    exact ha
  map_smul' c f := by
    apply Lp.ext
    have ha := C.ae_ball_of_vol R (AEEqFun.coeFn_smul c (f : C.Amb))
    filter_upwards [ha,(C.wLp_ball_memLp hz R (c • f)).coeFn_toLp,(C.wLp_ball_memLp hz R f).coeFn_toLp,
      Lp.coeFn_smul c ((C.wLp_ball_memLp hz R f).toLp _)] with z ha hcf hf hsmul
    rw [RingHom.id_apply,hsmul,hcf,Pi.smul_apply,hf]
    exact ha

noncomputable def wLpBallOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ) :
    C.wLp s p →L[ℂ] (Ball V R →₁[ballMeasure R] Lam V) :=
  (C.wLpBallLin hz R).mkContinuousOfExistsBound (by
    obtain ⟨M,hM,hMb⟩ := C.local_integral_norm_bound {(s,p)} isCompact_singleton
      (fun z hz' => by rw [Set.mem_singleton_iff.1 hz']; exact hz) 0 R
    refine ⟨M,fun f => ?_⟩
    rw [L1.norm_eq_integral_norm]
    change (∫ z : Ball V R, ‖((C.wLp_ball_memLp hz R f).toLp _) z‖ ∂ballMeasure R) ≤ M * ‖f‖
    rw [integral_congr_ae ((C.wLp_ball_memLp hz R f).coeFn_toLp.mono fun z h => congrArg norm h)]
    rw [ballMeasure, integral_subtype_comap (μ := (volume : Measure V)) (s := Metric.closedBall (0 : V) R) measurableSet_closedBall (fun z => ‖(f : C.Amb) z‖)]
    have hf := (C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 f.2).integrableOn_isCompact (isCompact_closedBall (0:V) R)
    refine (integral_mono_measure (Measure.restrict_mono_measure C.volume_le_vol _) (.of_forall fun _ => norm_nonneg _) hf.norm).trans ?_
    have he : {z : V | C.dist 0 z ≤ R} = Metric.closedBall (0:V) R := by ext z; simp [C.dist_zero_left]
    rw [C.norm_wLp,← he]
    exact hMb (s,p) rfl (f : C.Amb) f.2 0 (by simp))

theorem wLpBallOp_ae {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ) (f : C.wLp s p) :
    C.wLpBallOp hz R f =ᵐ[ballMeasure R] fun z : Ball V R => (f : C.Amb) z :=
  (C.wLp_ball_memLp hz R f).coeFn_toLp

noncomputable def boundedWLin {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    (V →ᵇ Lam V) →ₗ[ℂ] C.wLp s p where
  toFun f := ⟨C.ambOf f,C.p336_ambOf_mem_of_memLp (C.bounded_wt_norm hz f).1⟩
  map_add' f g := by
    apply Subtype.ext
    change C.ambOf ((f+g : V →ᵇ Lam V) : V → Lam V) = C.ambOf f+C.ambOf g
    exact C.pt_ambOf_add f.continuous.aestronglyMeasurable g.continuous.aestronglyMeasurable
  map_smul' c f := by
    apply Subtype.ext
    change C.ambOf ((c • f : V →ᵇ Lam V) : V → Lam V) = c • C.ambOf f
    exact C.pt_ambOf_smul c f.continuous.aestronglyMeasurable

noncomputable def boundedWOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    (V →ᵇ Lam V) →L[ℂ] C.wLp s p :=
  (C.boundedWLin hz).mkContinuousOfExistsBound (by
    let E := eLpNorm (wt (V := V) s) p C.vol
    have hE : E ≠ ∞ := (C.p336_memLp_wt_real hz).eLpNorm_ne_top
    refine ⟨E.toReal,fun f => ?_⟩
    rw [C.norm_wLp]
    change (eLpNorm (fun x => wt s x • (C.ambOf f) x) p C.vol).toReal ≤ _
    rw [eLpNorm_congr_ae ((C.pt_coe_ambOf f.continuous.aestronglyMeasurable).mono fun x h => congrArg (fun z : Lam V => wt s x • z) h)]
    calc _ ≤ (‖f‖ₑ*E).toReal := ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top hE) (C.bounded_wt_norm hz f).2
      _ = _ := by rw [ENNReal.toReal_mul,toReal_enorm,mul_comm])

theorem boundedWOp_amb {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (f : V →ᵇ Lam V) :
    (C.boundedWOp hz f : C.Amb) = C.ambOf f := rfl

end Chart

end Bost.Lafforgue
