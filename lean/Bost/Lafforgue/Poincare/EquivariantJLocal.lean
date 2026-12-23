module

public import Bost.Lafforgue.Poincare.EquivariantKCompact

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem KOp_input_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ) :
    IsCompactOperator ((C.KOp (s := s) hz.2.1).comp (C.restrictWOp R)) := by
  obtain ⟨r,hr⟩ := C.Kraw_propagation
  let T := R+|r|
  have he : (C.KOp (s := s) hz.2.1).comp (C.restrictWOp R) =
    ((C.restrictWOp T).comp (C.KOp hz.2.1)).comp (C.restrictWOp R) := by
    ext f
    let v := C.restrictWOp R f
    have hK := C.KOp_coe hz.2.1 v
    have hR := C.restrictWOp_coe T (C.KOp hz.2.1 v)
    rw [C.Kraw_congr_ae (C.restrictWOp_coe R f)] at hK
    change (((C.KOp hz.2.1 v : C.wLp s p) : C.Amb) : V → Lam V) =ᵐ[C.vol]
      ((C.restrictWOp T (C.KOp hz.2.1 v) : C.Amb) : V → Lam V)
    filter_upwards [hK,hR] with y hk ht
    rw [ht]
    by_cases h : ‖y‖ ≤ T
    · rw [restrictRaw_in _ h]
    · rw [restrictRaw_out _ (lt_of_not_ge h),hk]
      apply hr
      intro z hz'
      apply restrictRaw_out
      have hd := C.dist_triangle 0 z y
      rw [C.dist_zero_left,C.dist_zero_left,C.dist_comm z y] at hd
      dsimp [T] at h
      linarith [le_abs_self r]
  rw [he]
  exact (C.KOp_local_compact hz T).comp_clm _

noncomputable def JformOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (_hz : C.region s p) : C.wLp s p →L[ℂ] C.wLp s p :=
  (ContinuousLinearMap.snd ℂ ℂ (C.wLp s p)).comp ((C.Jop s p).comp (ContinuousLinearMap.inr ℂ ℂ (C.wLp s p)))

theorem JformOp_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (f : C.wLp s p) :
    ((C.JformOp hz f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.Kraw (f : C.Amb) + C.Iraw (C.Eraw (f : C.Amb)) := by
  have h := (C.Jop_apply hz (0,f)).2
  change (C.JformOp hz f : C.Amb) = C.ambOf (C.Jraw (0,(f : C.Amb))).2 at h
  rw [h]
  exact (C.pt_coe_ambOf (C.p336_aesm_Jraw hz 0 f.2)).trans (.of_forall fun y => by rw [C.Jraw_eq])

omit [MeasurableSpace V] [BorelSpace V] in
theorem Iraw_local_congr {R : ℝ} {f g : V → Lam V} (h : ∀ x, ‖x‖ ≤ R → f x = g x) (y : V) (hy : ‖y‖ ≤ R) :
    C.Iraw f y = C.Iraw g y := by
  have he (k : ℕ) : C.radialAt 0 (C.unfrm f) k y = C.radialAt 0 (C.unfrm g) k y := by
    rw [C.radialAt_zero,C.radialAt_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hz : ‖t • y‖ ≤ R := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]; exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hy
    simp only [unfrm,h _ hz]
  ext k v
  simp only [Iraw,frmT,frm,PiLp.toLp_apply,he]

theorem localEcutOp_eq_on_ball {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ) (hR : 0 < R)
    (f : C.wLp s p) (x : V) (hx : ‖x‖ ≤ R-1) :
    C.localEcutOp hz R hR f x = C.Eraw (f : C.Amb) x := by
  change ballExtendOp R hR (C.localEop hz R f) x = _
  rw [ballExtendOp_apply,C.localEop_apply,ballCut_eq_one hx,Complex.ofReal_one,one_smul,ballRetract_apply_inside hR x (by linarith)]

set_option backward.isDefEq.respectTransparency false in
theorem JformOp_local_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ) :
    IsCompactOperator ((C.restrictWOp R).comp (C.JformOp hz)) := by
  let T := max 1 (R+1)
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  let S := (C.IBCFOp hz).comp (C.localEcutOp hz T hT)
  have he : (C.restrictWOp R).comp (C.JformOp hz) = (C.restrictWOp R).comp (C.KOp hz.2.1) + (C.restrictWOp R).comp S := by
    ext f
    change (((C.restrictWOp R (C.JformOp hz f) : C.wLp s p) : C.Amb) : V → Lam V) =ᵐ[C.vol]
      ((C.restrictWOp R (C.KOp hz.2.1 f) + C.restrictWOp R (S f) : C.wLp s p) : C.Amb)
    rw [Submodule.coe_add]
    have hS : ((S f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.Iraw (C.localEcutOp hz T hT f) := by
      change (((C.IBCFOp hz (C.localEcutOp hz T hT f) : C.wLp s p) : C.Amb) : V → Lam V) =ᵐ[C.vol] _
      rw [C.IBCFOp_apply]
      exact C.pt_coe_ambOf (C.continuous_Iraw (C.localEcutOp hz T hT f).continuous).aestronglyMeasurable
    filter_upwards [AEEqFun.coeFn_add (C.restrictWOp R (C.KOp hz.2.1 f) : C.Amb) (C.restrictWOp R (S f) : C.Amb),
      C.restrictWOp_coe R (C.JformOp hz f),C.restrictWOp_coe R (C.KOp hz.2.1 f),C.restrictWOp_coe R (S f),
      C.JformOp_coe hz f,C.KOp_coe hz.2.1 f,hS] with y ha hj hk hs hj' hk' hs'
    rw [ha]
    change (C.restrictWOp R (C.JformOp hz f) : C.Amb) y =
      (C.restrictWOp R (C.KOp hz.2.1 f) : C.Amb) y + (C.restrictWOp R (S f) : C.Amb) y
    rw [hj,hk,hs]
    by_cases hy : ‖y‖ ≤ R
    · simp only [restrictRaw_in _ hy,hj',hk',hs',Pi.add_apply]
      congr 1
      exact (C.Iraw_local_congr (fun x hx => C.localEcutOp_eq_on_ball hz T hT f x (by dsimp [T]; linarith [le_max_right 1 (R+1)])) y hy).symm
    · simp only [restrictRaw_out _ (lt_of_not_ge hy),add_zero]
  rw [he]
  exact (C.KOp_local_compact hz R).add (((C.localEcutOp_compact hz T hT).clm_comp (C.IBCFOp hz)).clm_comp (C.restrictWOp R))

set_option backward.isDefEq.respectTransparency false in
theorem JformOp_input_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ) :
    IsCompactOperator ((C.JformOp hz).comp (C.restrictWOp R)) := by
  obtain ⟨T,hT,hTb⟩ := C.localEcutOp_restrict hz R
  let S := (C.IBCFOp hz).comp ((C.localEcutOp hz T hT).comp (C.restrictWOp R))
  have he : (C.JformOp hz).comp (C.restrictWOp R) = (C.KOp hz.2.1).comp (C.restrictWOp R) + S := by
    ext f
    let v := C.restrictWOp R f
    change ((C.JformOp hz v : C.Amb) : V → Lam V) =ᵐ[C.vol] ((C.KOp hz.2.1 v + S f : C.wLp s p) : C.Amb)
    rw [Submodule.coe_add]
    have hS : ((S f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.Iraw (C.Eraw (v : C.Amb)) := by
      change (((C.IBCFOp hz (C.localEcutOp hz T hT v) : C.wLp s p) : C.Amb) : V → Lam V) =ᵐ[C.vol] _
      rw [C.IBCFOp_apply]
      have h := hTb f
      rw [← C.Eraw_congr_ae (C.restrictWOp_coe R f)] at h
      exact (C.pt_coe_ambOf (C.continuous_Iraw (C.localEcutOp hz T hT v).continuous).aestronglyMeasurable).trans
        (.of_forall fun y => congrFun (congrArg C.Iraw h) y)
    filter_upwards [C.JformOp_coe hz v,C.KOp_coe hz.2.1 v,hS,AEEqFun.coeFn_add (C.KOp hz.2.1 v : C.Amb) (S f : C.Amb)] with y hj hk hs ha
    rw [hj,ha]
    change C.Kraw (v : C.Amb) y + C.Iraw (C.Eraw (v : C.Amb)) y = (C.KOp hz.2.1 v : C.Amb) y + (S f : C.Amb) y
    rw [hk,hs]
  rw [he]
  exact (C.KOp_input_compact hz R).add (((C.localEcutOp_compact hz T hT).comp_clm _).clm_comp (C.IBCFOp hz))

end Chart

end Bost.Lafforgue
