module

public import Bost.Lafforgue.Poincare.EquivariantNearInput

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem actAmb_ambOf_eq (g : Q) {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol) :
    C.actAmb g (C.ambOf f) = C.ambOf (C.actRaw g f) := by
  unfold actAmb
  exact C.pt_ambOf_congr (C.pt_aesm_actRaw g (C.ambOf f).aestronglyMeasurable)
    (C.pt_actRaw_congr g (C.pt_coe_ambOf hf))

noncomputable def radialResidual (g : Q) (f : V → Lam V) : V → Lam V :=
  C.radialRaw (g • (0 : V)) f - C.Iraw f

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialResidual_eq (g : Q) (f : V → Lam V) :
    C.radialResidual g f = C.actRaw g (C.Iraw (C.actRaw g⁻¹ f)) - C.Iraw f := by
  change C.radialRaw (g • (0 : V)) f - C.radialRaw 0 f =
    C.actRaw g (C.radialRaw 0 (C.actRaw g⁻¹ f)) - C.radialRaw 0 f
  rw [C.actRaw_radialRaw, C.actRaw_inv_cancel]

theorem radialDiffOp_amb {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (g : Q) (f : V →ᵇ Lam V) :
    (C.radialDiffOp hz g f : C.Amb) = C.ambOf (C.radialResidual g (f : V → Lam V)) := by
  change C.actAmb g ((C.IBCFOp hz (C.actBCFOp g⁻¹ f) : C.wLp s p) : C.Amb) -
    ((C.IBCFOp hz f : C.wLp s p) : C.Amb) = _
  rw [C.IBCFOp_apply, C.IBCFOp_apply]
  have hc := C.continuous_Iraw ((C.actBCFOp g⁻¹ f).continuous)
  rw [C.actAmb_ambOf_eq g hc.aestronglyMeasurable,
    ← C.ambOf_sub (C.pt_aesm_actRaw g hc.aestronglyMeasurable) (C.continuous_Iraw f.continuous).aestronglyMeasurable,
    C.radialResidual_eq]
  rfl

noncomputable def JresidualOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q) :
    C.wLp s p →L[ℂ] C.wLp s p :=
  (C.actOp s p hz.2.2.1.le g).comp ((ContinuousLinearMap.snd ℂ ℂ (C.wLp s p)).comp
    ((C.Jop s p).comp ((ContinuousLinearMap.inr ℂ ℂ (C.wLp s p)).comp (C.actOp s p hz.2.2.1.le g⁻¹)))) -
    ((ContinuousLinearMap.snd ℂ ℂ (C.wLp s p)).comp ((C.Jop s p).comp (ContinuousLinearMap.inr ℂ ℂ (C.wLp s p))))

private theorem actJop_amb {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q)
    (f : C.wLp s p) :
    let u := C.actOp s p hz.2.2.1.le g⁻¹ f
    C.actAmb g ((C.Jop s p (0,u)).2 : C.Amb) =
      C.ambOf (C.actRaw g (C.Jraw (0,C.actRaw g⁻¹ (f : C.Amb))).2) := by
  let u := C.actOp s p hz.2.2.1.le g⁻¹ f
  have ha : (u : C.Amb) = C.actAmb g⁻¹ (f : C.Amb) := rfl
  have hco : ((u : C.Amb) : V → Lam V) =ᵐ[C.vol] C.actRaw g⁻¹ (f : C.Amb) := ha ▸ C.pt_coe_actAmb g⁻¹ (f : C.Amb)
  have h := C.pt_ambOf_congr (C.p336_aesm_Jraw hz 0 u.2) (C.Jraw_congr_ae 0 hco).2
  have hm := C.p336_aesm_Jraw hz 0 (C.pt_memLp_actRaw g⁻¹ (f : C.Amb) f.2)
  exact (congrArg (C.actAmb g) (((C.Jop_apply hz (0,u)).2).trans h)).trans (C.actAmb_ambOf_eq g hm)

private theorem Jraw_residual_snd (g : Q) (f : V → Lam V) :
    C.actRaw g (C.Jraw (0,C.actRaw g⁻¹ f)).2-(C.Jraw (0,f)).2 = C.radialResidual g (C.Eraw f) := by
  rw [C.Jraw_conj_snd, C.Jraw_eq]
  change C.Kraw f + C.radialRaw (g • (0 : V)) (C.Eraw f) - (C.Kraw f + C.Iraw (C.Eraw f)) =
    C.radialRaw (g • (0 : V)) (C.Eraw f) - C.Iraw (C.Eraw f)
  rw [add_sub_add_left_eq_sub]

theorem JresidualOp_amb {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q)
    (f : C.wLp s p) : (C.JresidualOp hz g f : C.Amb) = C.ambOf (C.radialResidual g (C.Eraw (f : C.Amb))) := by
  let u := C.actOp s p hz.2.2.1.le g⁻¹ f
  let L := C.actRaw g (C.Jraw (0,C.actRaw g⁻¹ (f : C.Amb))).2
  let R := (C.Jraw (0,(f : C.Amb))).2
  have hL := C.pt_aesm_actRaw g (C.p336_aesm_Jraw hz 0 (C.pt_memLp_actRaw g⁻¹ (f : C.Amb) f.2))
  have hR := C.p336_aesm_Jraw hz 0 f.2
  calc
    _ = C.actAmb g ((C.Jop s p (0,u)).2 : C.Amb)-((C.Jop s p (0,f)).2 : C.Amb) := rfl
    _ = C.ambOf L-C.ambOf R := congrArg₂ (·-·) (C.actJop_amb hz g f) (C.Jop_apply hz (0,f)).2
    _ = C.ambOf (L-R) := (C.ambOf_sub hL hR).symm
    _ = _ := congrArg C.ambOf (C.Jraw_residual_snd g (f : C.Amb))

theorem JresidualOp_restrict_eq {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (R : ℝ) : ∃ T : ℝ, ∃ hT : 0 < T, ∀ g : Q, (C.JresidualOp hz g).comp (C.restrictWOp R) =
      (C.nearRadialDiffOp hz g T hT).comp (C.restrictWOp R) := by
  obtain ⟨T,hT,hcut⟩ := C.localEcutOp_restrict hz R
  refine ⟨T,hT,fun g => ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  change (C.JresidualOp hz g (C.restrictWOp R f) : C.Amb) =
      (C.radialDiffOp hz g (C.localEcutOp hz T hT (C.restrictWOp R f)) : C.Amb)
  have ha := C.JresidualOp_amb hz g (C.restrictWOp R f)
  have hb := C.radialDiffOp_amb hz g (C.localEcutOp hz T hT (C.restrictWOp R f))
  exact ha.trans ((congrArg (fun u : V → Lam V => C.ambOf (C.radialResidual g u))
    ((C.Eraw_congr_ae (C.restrictWOp_coe R f)).trans (hcut f).symm)).trans hb.symm)

theorem JresidualOp_restrict_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (g : Q) (R : ℝ) : IsCompactOperator ((C.JresidualOp hz g).comp (C.restrictWOp R)) := by
  obtain ⟨T,hT,he⟩ := C.JresidualOp_restrict_eq hz R
  let P (S : C.wLp s p →L[ℂ] C.wLp s p) : Prop := IsCompactOperator S
  exact (congrArg P (he g).symm).mp ((C.nearRadialDiffOp_compact hz g T hT).comp_clm (C.restrictWOp R))

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_actRaw_fixed (g : Q) {f : V → Lam V} (hf : Continuous f) : Continuous (C.actRaw g f) := by
  have h1 : Continuous fun q : Q × V => C.actRaw q.1 f q.2 := C.pt_continuous_actRaw hf
  have h2 : Continuous fun x : V => (g,x) := continuous_const.prodMk continuous_id
  have h3 : Continuous ((fun q : Q × V => C.actRaw q.1 f q.2) ∘ fun x : V => (g,x)) := h1.comp h2
  exact h3

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_radialResidual (g : Q) {f : V → Lam V} (hf : Continuous f) : Continuous (C.radialResidual g f) := by
  rw [C.radialResidual_eq]
  exact (C.continuous_actRaw_fixed g (C.continuous_Iraw (C.continuous_actRaw_fixed g⁻¹ hf))).sub
    (C.continuous_Iraw hf)

theorem JresidualOp_compl_small_uniform {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (ρ ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ g : Q, ‖g • (0 : V)‖ ≤ ρ → ∀ f : C.wLp s p,
      ‖C.JresidualOp hz g (f - C.restrictWOp R f)‖ ≤ ε * ‖f‖ := by
  obtain ⟨R,hR⟩ := C.Jraw_conj_far {(s,p)} isCompact_singleton
    (fun z hz' => by rw [Set.mem_singleton_iff.1 hz']; exact hz) ρ ε hε
  refine ⟨R,fun g hg f => ?_⟩
  let v : C.wLp s p := f - C.restrictWOp R f
  let u : V → Lam V := ((f : C.Amb) : V → Lam V) - restrictRaw R (f : C.Amb)
  have huv : ((v : C.Amb) : V → Lam V) =ᵐ[C.vol] u := C.restrictWOp_compl_coe R f
  have hwuv : (fun x => wt s x • ((v : C.Amb) : V → Lam V) x) =ᵐ[C.vol] fun x => wt s x • u x :=
    huv.mono fun x hx => congrArg (fun z : Lam V => wt s x • z) hx
  have hu : MemLp (fun x => wt s x • u x) p C.vol := v.2.ae_eq hwuv
  have hu0 (x : V) (hx : ‖x‖ ≤ R) : u x = 0 := by
    simp only [u, Pi.sub_apply, restrictRaw_in _ hx, sub_self]
  have hb := hR g hg (s,p) rfl u hu hu0
  rw [C.Jraw_conj_snd, C.Jraw_eq] at hb
  have hb' : eLpNorm (fun x => wt s x • C.radialResidual g (C.Eraw u) x) p C.vol ≤
      ENNReal.ofReal ε * eLpNorm (fun x => wt s x • u x) p C.vol := by
    simpa only [Pi.add_apply, add_sub_add_left_eq_sub, radialResidual, Pi.sub_apply, Iraw, radialRaw] using hb
  have hucont := C.continuous_Eraw (C.locallyIntegrable_of_memLp_wt hz.1.le hz.2.1 hu)
  have hco : (((C.JresidualOp hz g v : C.wLp s p) : C.Amb) : V → Lam V) =ᵐ[C.vol] C.radialResidual g (C.Eraw u) := by
    rw [C.JresidualOp_amb hz, C.Eraw_congr_ae huv]
    exact C.pt_coe_ambOf (C.continuous_radialResidual g hucont).aestronglyMeasurable
  have hco' : (fun x => wt s x • (((C.JresidualOp hz g v : C.wLp s p) : C.Amb) : V → Lam V) x) =ᵐ[C.vol]
      fun x => wt s x • C.radialResidual g (C.Eraw u) x := hco.mono fun x hx => congrArg (fun z : Lam V => wt s x • z) hx
  have hvnorm : (eLpNorm (fun x => wt s x • u x) p C.vol).toReal = ‖v‖ :=
    (congrArg ENNReal.toReal (eLpNorm_congr_ae (p := p) hwuv)).symm.trans (C.norm_wLp s p v).symm
  change ‖C.JresidualOp hz g v‖ ≤ ε * ‖f‖
  rw [C.norm_wLp, eLpNorm_congr_ae hco']
  calc (eLpNorm (fun x => wt s x • C.radialResidual g (C.Eraw u) x) p C.vol).toReal ≤
      (ENNReal.ofReal ε * eLpNorm (fun x => wt s x • u x) p C.vol).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_ne_top) hb'
    _ = ε * ‖v‖ := ENNReal.toReal_mul.trans (congrArg₂ (·*·) (ENNReal.toReal_ofReal hε.le) hvnorm)
    _ ≤ ε * ‖f‖ := mul_le_mul_of_nonneg_left (C.restrictWOp_compl_norm R f) hε.le

theorem JresidualOp_compl_small {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (g : Q) (ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ f : C.wLp s p,
      ‖C.JresidualOp hz g (f - C.restrictWOp R f)‖ ≤ ε * ‖f‖ := by
  obtain ⟨R,hR⟩ := C.JresidualOp_compl_small_uniform hz ‖g • (0 : V)‖ ε hε
  exact ⟨R,hR g le_rfl⟩

private theorem compact_of_cutoff_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (S : ℝ → E →L[ℂ] E)
    (hS : ∀ r, IsCompactOperator (T.comp (S r)))
    (happrox : ∀ ε > 0, ∃ r, ∀ f, ‖T (f-S r f)‖ ≤ ε*‖f‖) : IsCompactOperator T := by
  let A : Set (E →L[ℂ] E) := {T | IsCompactOperator T}
  have hA : IsClosed A := isClosed_setOfPred_isCompactOperator
  have h : T ∈ closure A := Metric.mem_closure_iff.2 (fun ε hε => by
    obtain ⟨r,hr⟩ := happrox (ε/2) (half_pos hε)
    refine ⟨T.comp (S r),hS r,?_⟩
    rw [dist_eq_norm]
    have hn : ‖T-T.comp (S r)‖ ≤ ε/2 := (T-T.comp (S r)).opNorm_le_bound (half_pos hε).le (fun f => by
      simpa only [map_sub,sub_apply,ContinuousLinearMap.comp_apply] using hr f)
    exact hn.trans_lt (half_lt_self hε))
  rw [hA.closure_eq] at h
  exact h

theorem JresidualOp_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q) :
    IsCompactOperator (C.JresidualOp hz g) :=
  compact_of_cutoff_approx (E := C.wLp s p) (C.JresidualOp hz g) (C.restrictWOp (s := s) (p := p))
    (C.JresidualOp_restrict_compact hz g) (C.JresidualOp_compl_small hz g)

end Chart

end Bost.Lafforgue
