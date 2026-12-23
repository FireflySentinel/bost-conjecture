module

public import Bost.Lafforgue.Poincare.EquivariantWeightMultiplier

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def weightFormOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (α : ℝ) (g : Q) : C.wLp s p →L[ℂ] C.wLp s p :=
  C.scalarMulOp (C.realWeightRatio α g) (C.realWeightRatio_smooth α g).continuous
    (weightRatioM_nonneg (V := V) α g) (C.realWeightRatio_bound α g)

theorem weightFormOp_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (α : ℝ) (g : Q) (f : C.wLp s p) :
    ((C.weightFormOp α g f : C.Amb) : V → Lam V) =ᵐ[C.vol] fun y => C.weightRatio α g y • (f : C.Amb) y :=
  C.scalarMulOp_coe (C.realWeightRatio α g) (C.realWeightRatio_smooth α g).continuous _ _ f

theorem weightFormOp_comm_restrict {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (α : ℝ) (g : Q) (R : ℝ) :
    (C.weightFormOp (s := s) (p := p) α g).comp (C.restrictWOp R) = (C.restrictWOp R).comp (C.weightFormOp α g) :=
  C.pointFieldOp_comm_restrict _ _ _ _ R

noncomputable def weightJformComm {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) : C.wLp s p →L[ℂ] C.wLp s p :=
  (C.JformOp hz).comp (C.weightFormOp α g) - (C.weightFormOp α g).comp (C.JformOp hz)

theorem weightJformComm_localized_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) (R : ℝ) :
    IsCompactOperator ((C.weightJformComm hz α g).comp (C.restrictWOp R)) := by
  let M := C.weightFormOp (s := s) (p := p) α g
  let J := C.JformOp hz
  let P := C.restrictWOp (s := s) (p := p) R
  have he : (C.weightJformComm hz α g).comp P = (J.comp P).comp M - M.comp (J.comp P) := by
    ext f
    have hcomm := DFunLike.congr_fun (C.weightFormOp_comm_restrict (s := s) (p := p) α g R) f
    change M (P f) = P (M f) at hcomm
    simp only [weightJformComm,ContinuousLinearMap.comp_apply,sub_apply,M,J,P] at *
    rw [hcomm]
  rw [he]
  exact ((C.JformOp_input_compact hz R).comp_clm M).sub ((C.JformOp_input_compact hz R).clm_comp M)

theorem weightJformComm_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) (f : C.wLp s p)
    {u : V → Lam V} (hu : (f : C.Amb) =ᵐ[C.vol] u) :
    ((C.weightJformComm hz α g f : C.Amb) : V → Lam V) =ᵐ[C.vol] fun y =>
      (C.Jraw (0,fun x => C.weightRatio α g x • u x)).2 y - C.weightRatio α g y • (C.Jraw (0,u)).2 y := by
  let M := C.weightFormOp (s := s) (p := p) α g
  let J := C.JformOp hz
  have hM := C.weightFormOp_coe α g f
  have hMu : ((M f : C.Amb) : V → Lam V) =ᵐ[C.vol] fun y => C.weightRatio α g y • u y :=
    hM.trans (hu.mono fun y hy => congrArg (fun v : Lam V => C.weightRatio α g y • v) hy)
  have hJ (v : C.wLp s p) : ((J v : C.Amb) : V → Lam V) =ᵐ[C.vol] (C.Jraw (0,(v : C.Amb))).2 := by
    rw [C.Jraw_eq]
    exact C.JformOp_coe hz v
  have h1 := (hJ (M f)).trans (C.Jraw_congr_ae 0 hMu).2
  have h2 := (hJ f).trans (C.Jraw_congr_ae 0 hu).2
  change (((J (M f)-M (J f) : C.wLp s p) : C.Amb) : V → Lam V) =ᵐ[C.vol] _
  rw [Submodule.coe_sub]
  filter_upwards [AEEqFun.coeFn_sub (J (M f) : C.Amb) (M (J f) : C.Amb),h1,h2,C.weightFormOp_coe α g (J f)] with y hsub ha hb hc
  rw [hsub,Pi.sub_apply,ha,hc,hb]

theorem weightJformComm_compl_small {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ f : C.wLp s p, ‖C.weightJformComm hz α g (f-C.restrictWOp R f)‖ ≤ ε*‖f‖ := by
  obtain ⟨R,hR⟩ := C.Jraw_weightRatio_commutator_far {(s,p)} isCompact_singleton
    (fun z hz' => by rw [Set.mem_singleton_iff.1 hz']; exact hz) |α| ‖g • (0 : V)‖ ε hε
  refine ⟨R,fun f => ?_⟩
  let v := f-C.restrictWOp R f
  have hfa := C.aesm_of_memLp_wt f.2
  let u₀ := hfa.mk (f : C.Amb)
  let u := u₀ - restrictRaw R u₀
  have hf₀ : (f : C.Amb) =ᵐ[C.vol] u₀ := hfa.ae_eq_mk
  have hu : ((v : C.Amb) : V → Lam V) =ᵐ[C.vol] u := by
    filter_upwards [C.restrictWOp_compl_coe R f,hf₀] with y hy hy'
    rw [hy]
    by_cases h : ‖y‖ ≤ R
    · simp only [u,Pi.sub_apply,restrictRaw_in _ h,hy']
    · simp only [u,Pi.sub_apply,restrictRaw_out _ (lt_of_not_ge h),hy']
  have hwuv : (fun y => wt s y • (v : C.Amb) y) =ᵐ[C.vol] (fun y => wt s y • u y) := hu.mono fun y hy => congrArg (fun v : Lam V => wt s y • v) hy
  have hum : MemLp (fun y => wt s y • u y) p C.vol := v.2.ae_eq hwuv
  have h₀m := hfa.stronglyMeasurable_mk.measurable
  have hfm : Measurable u := h₀m.sub (h₀m.indicator measurableSet_closedBall)
  have hu₀ (x : V) (hx : ‖x‖ ≤ R) : u x = 0 := by simp only [u,Pi.sub_apply,restrictRaw_in _ hx,sub_self]
  have h := hR (s,p) rfl α g le_rfl le_rfl u hfm hum hu₀
  have hco := C.weightJformComm_coe hz α g v hu
  change ‖C.weightJformComm hz α g v‖ ≤ ε*‖f‖
  rw [C.norm_wLp,eLpNorm_congr_ae (hco.mono fun y hy => congrArg (fun w : Lam V => wt s y • w) hy)]
  calc _ ≤ (ENNReal.ofReal ε * eLpNorm (fun y => wt s y • u y) p C.vol).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hum.eLpNorm_ne_top) h
    _ = ε*‖v‖ := by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hε.le,C.norm_wLp,eLpNorm_congr_ae hwuv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (C.restrictWOp_compl_norm R f) hε.le

theorem weightJformComm_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) :
    IsCompactOperator (C.weightJformComm hz α g) := by
  let A : Set (C.wLp s p →L[ℂ] C.wLp s p) := {T | IsCompactOperator T}
  have hA : IsClosed A := isClosed_setOfPred_isCompactOperator
  have h : C.weightJformComm hz α g ∈ closure A := Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨R,hR⟩ := C.weightJformComm_compl_small hz α g (ε/2) (half_pos hε)
    let S := (C.weightJformComm hz α g).comp (C.restrictWOp R)
    refine ⟨S,C.weightJformComm_localized_compact hz α g R,?_⟩
    rw [dist_eq_norm]
    have hn : ‖C.weightJformComm hz α g-S‖ ≤ ε/2 :=
      (C.weightJformComm hz α g-S).opNorm_le_bound (half_pos hε).le (fun f => by
        simp only [S,sub_apply,ContinuousLinearMap.comp_apply,← map_sub]
        exact hR f)
    exact hn.trans_lt (half_lt_self hε)
  rw [hA.closure_eq] at h
  exact h

end Chart

end Bost.Lafforgue
