module

public import Bost.Lafforgue.Poincare.EquivariantKernelFamily

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

set_option backward.isDefEq.respectTransparency false in
noncomputable def avgCutFamilyOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R b : ℝ) (hb : b < 1) :
    C.wLp s p →L[ℂ] KernelFamily V R := ContinuousLinearMap.pi fun k => C.avgCutOp hz k R b hb

set_option backward.isDefEq.respectTransparency false in
theorem avgCutFamilyOp_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R b : ℝ) (hb : b < 1) :
    IsCompactOperator (C.avgCutFamilyOp hz R b hb) := by
  choose A hA hAb using fun k : Fin (Module.finrank ℝ V+1) =>
    (C.avgCutOp_compact hz k R b hb).image_closedBall_subset_compact 1
  refine ⟨Set.pi univ A,isCompact_univ_pi hA,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : C.wLp s p) one_pos] with f hf
  exact fun k _ => hAb k ⟨f,hf,rfl⟩

theorem avgCutOp_eq_of_ae {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (k : ℕ) (R b : ℝ) (hb : b < 1)
    (f : C.wLp s p) {u : V → Lam V} (hu : (f : C.Amb) =ᵐ[C.vol] u) (x y : Ball V R) :
    C.avgCutOp hz k R b hb f (x,y) = ∫ t in Ioc (0:ℝ) b, ∫ w, C.tauW x w • C.schG (C.unfrm u) k w t y ∂C.vol ∂volume := by
  rw [C.avgCutOp_eq hz k R b hb]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have ht' : t ≠ 1 := (ht.2.trans_lt hb).ne
  rw [C.avgKernel_integral k x y ht' _,C.avgKernel_integral k x y ht' _]
  apply integral_congr_ae
  filter_upwards [ae_mono C.volume_le_vol (C.sch_unfrm_congr hu)] with z h
  rw [h (k+1)]

theorem kernelFamilyRaw_eq_avgHomSet {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R' b : ℝ) (hb : b < 1)
    (hR' : 0 < R') (f : C.wLp s p) {u : V → Lam V} (hu : (f : C.Amb) =ᵐ[C.vol] u)
    (hus : StronglyMeasurable u) (hul : LocallyIntegrable u C.vol) (x : V) (hx : ‖x‖ ≤ R') :
    ∀ᵐ y ∂C.vol, ‖y‖ ≤ R' → ∀ k, kernelFamilyRaw R' hR' (C.avgCutFamilyOp hz R' b hb f) x k y =
      C.avgHomSet (Ioc 0 b) x (C.unfrm u) k y := by
  have hω := C.sch_sm_unfrm hus
  filter_upwards [C.sch_chain_ae_lt_top (C.sch_measurable_nrm hω) (C.sch_local_unfrm hul) 0 (fun _ => x)] with y hy hny k
  by_cases hk : k < Module.finrank ℝ V+1
  · have hrx : ballRetract R' hR' x = ⟨x,mem_closedBall_zero_iff.2 hx⟩ := Subtype.ext (ballRetract_apply_inside hR' x hx)
    have hry : ballRetract R' hR' y = ⟨y,mem_closedBall_zero_iff.2 hny⟩ := Subtype.ext (ballRetract_apply_inside hR' y hny)
    rw [kernelFamilyRaw,dite_eq_left hk,hrx,hry]
    change C.avgCutOp hz k R' b hb f (⟨x,mem_closedBall_zero_iff.2 hx⟩,⟨y,mem_closedBall_zero_iff.2 hny⟩) = _
    rw [C.avgCutOp_eq_of_ae hz k R' b hb f hu,C.avgHomSet_eq_iterated (fun t ht => ⟨ht.1,ht.2.trans hb.le⟩) hω x y k hy]
  · rw [kernelFamilyRaw,dite_eq_right hk,sch_alt_eq_zero (by omega : Module.finrank ℝ V < k) (C.avgHomSet (Ioc 0 b) x (C.unfrm u) k y)]

noncomputable def localKapproxOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R R' b : ℝ) (hR' : 0 < R') (hb : b < 1) :
    C.wLp s p →L[ℂ] C.wLp s p := (C.kernelFamilyOp hz.2.1 R R' hR').comp (C.avgCutFamilyOp hz R' b hb)

theorem localKapproxOp_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R R' b : ℝ) (hR' : 0 < R') (hb : b < 1) :
    IsCompactOperator (C.localKapproxOp hz R R' b hR' hb) :=
  (C.avgCutFamilyOp_compact hz R' b hb).clm_comp (C.kernelFamilyOp hz.2.1 R R' hR')

theorem localKapproxOp_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R R' b : ℝ) (hR' : 0 < R') (hb : b < 1)
    (hRR' : R+2*Real.sqrt 2 ≤ R') (f : C.wLp s p) {u : V → Lam V} (hu : (f : C.Amb) =ᵐ[C.vol] u)
    (hus : StronglyMeasurable u) (hul : LocallyIntegrable u C.vol) :
    ((C.localKapproxOp hz R R' b hR' hb f : C.Amb) : V → Lam V) =ᵐ[C.vol] restrictRaw R (C.KrawSet (Ioc 0 b) u) := by
  let F := C.avgCutFamilyOp hz R' b hb f
  let H := kernelFamilyRaw R' hR' F
  let G := fun x => C.avgHomSet (Ioc 0 b) x (C.unfrm u)
  have hc : ∀ x, ‖x‖ ≤ R+Real.sqrt 2 → ∀ᵐ z ∂C.vol, ‖z‖ ≤ R+2*Real.sqrt 2 → ∀ k, H x k z = G x k z := by
    intro x hx
    have hx' : ‖x‖ ≤ R' := by linarith [Real.sqrt_nonneg 2]
    filter_upwards [C.kernelFamilyRaw_eq_avgHomSet hz R' b hb hR' f hu hus hul x hx'] with z hz' hz k
    exact hz' (hz.trans hRR') k
  have hfg := C.frmT_KlocFrom_local_congr_ae R
    (fun k => (kernelFamilyRaw_continuous R' hR' F k).stronglyMeasurable)
    (C.avgHomSet_measurable (Ioc 0 b) (C.unfrm u) (C.sch_sm_unfrm hus)) hc
  change ((C.kernelFamilyOp hz.2.1 R R' hR' F : C.Amb) : V → Lam V) =ᵐ[C.vol] _
  filter_upwards [C.kernelFamilyOp_coe (s := s) hz.2.1 R R' hR' F,hfg] with y hy hy'
  rw [hy]
  by_cases h : ‖y‖ ≤ R
  · simp only [kernelFamilyOutput,restrictRaw_in _ h,KrawSet]
    exact hy' h
  · simp only [kernelFamilyOutput,restrictRaw_out _ (lt_of_not_ge h)]

theorem KOp_local_error {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R R' : ℝ) (hR' : 0 < R')
    (hRR' : R+2*Real.sqrt 2 ≤ R') : ∃ M : ℝ, 0 ≤ M ∧ ∀ b : ℝ, ∀ hb : b < 1, 0 ≤ b → ∀ f : C.wLp s p,
      ‖C.restrictWOp R (C.KOp hz.2.1 f) - C.localKapproxOp hz R R' b hR' hb f‖ ≤ M*(1-b)*‖f‖ := by
  obtain ⟨M,hM,hMb⟩ := C.KrawSet_weighted_bound |s|
  refine ⟨M.toReal,ENNReal.toReal_nonneg,fun b hb hb₀ f => ?_⟩
  have hfa := C.aesm_of_memLp_wt f.2
  let u := hfa.mk (f : C.Amb)
  have hu : (f : C.Amb) =ᵐ[C.vol] u := hfa.ae_eq_mk
  have hus : StronglyMeasurable u := hfa.stronglyMeasurable_mk
  have huwt : (fun y => wt s y • (f : C.Amb) y) =ᵐ[C.vol] (fun y => wt s y • u y) :=
    hu.mono fun y hy => congrArg (fun w : Lam V => wt s y • w) hy
  have hum := f.2.ae_eq huwt
  have hul := C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 hum
  have hcoe := C.KOp_coe hz.2.1 f
  have hres := C.restrictWOp_coe R (C.KOp hz.2.1 f)
  have hraw : ((C.restrictWOp R (C.KOp hz.2.1 f) : C.Amb) : V → Lam V) =ᵐ[C.vol] restrictRaw R (C.Kraw u) := by
    rw [C.Kraw_congr_ae hu] at hcoe
    filter_upwards [hres,hcoe] with y hy hy'
    rw [hy]
    by_cases h : ‖y‖ ≤ R
    · simp only [restrictRaw_in _ h,hy']
    · simp only [restrictRaw_out _ (lt_of_not_ge h)]
  have happ := C.localKapproxOp_coe hz R R' b hR' hb hRR' f hu hus hul
  have htail := C.KrawSet_split hb₀ hb.le hus hul
  let A := C.restrictWOp R (C.KOp hz.2.1 f)
  let B := C.localKapproxOp hz R R' b hR' hb f
  have hdiff : (((A-B : C.wLp s p) : C.Amb) : V → Lam V) =ᵐ[C.vol] restrictRaw R (C.KrawSet (Ioc b 1) u) := by
    rw [Submodule.coe_sub]
    filter_upwards [AEEqFun.coeFn_sub (A : C.Amb) (B : C.Amb),hraw,happ,htail] with y hsub hr ha ht
    rw [hsub,Pi.sub_apply,hr,ha]
    by_cases h : ‖y‖ ≤ R
    · simp only [restrictRaw_in _ h,ht,Pi.add_apply,add_sub_cancel_left]
    · simp only [restrictRaw_out _ (lt_of_not_ge h),sub_self]
  have hbnd := hMb (Ioc b 1) measurableSet_Ioc (fun t ht => ⟨hb₀.trans_lt ht.1,ht.2⟩) s p le_rfl Fact.out hz.2.1 u hus
  have htailnorm : eLpNorm (fun y => wt s y • restrictRaw R (C.KrawSet (Ioc b 1) u) y) p C.vol ≤
    eLpNorm (fun y => wt s y • C.KrawSet (Ioc b 1) u y) p C.vol := by
    have he : (fun y => wt s y • restrictRaw R (C.KrawSet (Ioc b 1) u) y) =
        (Metric.closedBall (0:V) R).indicator (fun y => wt s y • C.KrawSet (Ioc b 1) u y) := by
      funext y
      by_cases h : ‖y‖ ≤ R
      · rw [restrictRaw_in _ h,indicator_of_mem (mem_closedBall_zero_iff.2 h)]
      · rw [restrictRaw_out _ (lt_of_not_ge h),indicator_of_notMem (fun hy => h (mem_closedBall_zero_iff.1 hy)),smul_zero]
    rw [he]
    exact eLpNorm_indicator_le _ measurableSet_closedBall.nullMeasurableSet
  change ‖A-B‖ ≤ _
  rw [C.norm_wLp,eLpNorm_congr_ae (hdiff.mono fun y hy => congrArg (fun w : Lam V => wt s y • w) hy)]
  have hfin : M * volume (Ioc b 1) * eLpNorm (fun z => wt s z • u z) p C.vol ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hM (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hum.eLpNorm_ne_top
  calc _ ≤ (M * volume (Ioc b 1) * eLpNorm (fun z => wt s z • u z) p C.vol).toReal := ENNReal.toReal_mono hfin (htailnorm.trans hbnd)
    _ = _ := by rw [ENNReal.toReal_mul,ENNReal.toReal_mul,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith),C.norm_wLp,eLpNorm_congr_ae huwt]

theorem KOp_local_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ) :
    IsCompactOperator ((C.restrictWOp R).comp (C.KOp (s := s) hz.2.1)) := by
  let R' := max 1 (R+2*Real.sqrt 2)
  have hR' : 0 < R' := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨M,hM,hMb⟩ := C.KOp_local_error hz R R' hR' (le_max_right _ _)
  let A : Set (C.wLp s p →L[ℂ] C.wLp s p) := {T | IsCompactOperator T}
  have hA : IsClosed A := isClosed_setOfPred_isCompactOperator
  have hc : (C.restrictWOp R).comp (C.KOp (s := s) hz.2.1) ∈ closure A := Metric.mem_closure_iff.2 fun ε hε => by
    let δ := min (1/2) (ε/(2*(M+1)))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let b := 1-δ
    have hb₀ : 0 ≤ b := by dsimp [b,δ]; linarith [min_le_left (1/2:ℝ) (ε/(2*(M+1)))]
    have hb : b < 1 := by dsimp [b]; linarith
    refine ⟨C.localKapproxOp hz R R' b hR' hb,C.localKapproxOp_compact hz R R' b hR' hb,?_⟩
    rw [dist_eq_norm]
    have hErr : ‖(C.restrictWOp R).comp (C.KOp (s := s) hz.2.1) - C.localKapproxOp hz R R' b hR' hb‖ ≤ M*(1-b) :=
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (by linarith)) (hMb b hb hb₀)
    refine hErr.trans_lt ?_
    have hδ' : δ*(2*(M+1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    dsimp [b]
    nlinarith
  rw [hA.closure_eq] at hc
  exact hc

end Chart

end Bost.Lafforgue
