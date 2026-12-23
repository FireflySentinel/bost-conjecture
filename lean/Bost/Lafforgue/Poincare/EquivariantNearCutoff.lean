module

public import Bost.Lafforgue.Poincare.EquivariantNearRadial

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem ballRetract_mem (R : ℝ) (hR : 0 < R) (x : V) :
    (R / max R ‖x‖) • x ∈ Metric.closedBall (0 : V) R := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR.le (hR.le.trans (le_max_left _ _)))]
  have hp : 0 < max R ‖x‖ := hR.trans_le (le_max_left _ _)
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

noncomputable def ballRetract (R : ℝ) (hR : 0 < R) : ContinuousMap V (Metric.closedBall (0 : V) R) := by
  have hpos (x : V) : max R ‖x‖ ≠ 0 := ne_of_gt (hR.trans_le (le_max_left _ _))
  have hc : Continuous fun x : V => (R / max R ‖x‖) • x :=
    (continuous_const.div (continuous_const.max continuous_norm) hpos).smul continuous_id
  exact ⟨fun x => ⟨(R / max R ‖x‖) • x, ballRetract_mem R hR x⟩, hc.subtype_mk _⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem ballRetract_apply_inside {R : ℝ} (hR : 0 < R) (x : V) (hx : ‖x‖ ≤ R) :
    ((ballRetract R hR x : Metric.closedBall (0 : V) R) : V) = x := by
  change (R / max R ‖x‖) • x = x
  rw [max_eq_left hx, div_self hR.ne', one_smul]

noncomputable def ballCut (R : ℝ) (x : V) : ℝ := max 0 (min 1 (R - ‖x‖))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem ballCut_nonneg (R : ℝ) (x : V) : 0 ≤ ballCut R x := le_max_left _ _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem ballCut_le_one (R : ℝ) (x : V) : ballCut R x ≤ 1 := max_le zero_le_one (min_le_left _ _)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem ballCut_eq_one {R : ℝ} {x : V} (hx : ‖x‖ ≤ R - 1) : ballCut R x = 1 := by
  unfold ballCut
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem ballCut_eq_zero {R : ℝ} {x : V} (hx : R ≤ ‖x‖) : ballCut R x = 0 := by
  unfold ballCut
  rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx))]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_ballCut (R : ℝ) : Continuous (ballCut (V := V) R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))

noncomputable def ballExtend (R : ℝ) (hR : 0 < R) (f : Metric.closedBall (0 : V) R →ᵇ Lam V) : V →ᵇ Lam V :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (ballCut R x : ℂ) • f (ballRetract R hR x),
      (Complex.continuous_ofReal.comp (continuous_ballCut R)).smul (f.continuous.comp (ballRetract R hR).continuous)⟩
    (2 * ‖f‖) (by
      have h (x : V) : ‖(ballCut R x : ℂ) • f (ballRetract R hR x)‖ ≤ ‖f‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ballCut_nonneg R x)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ballCut_le_one R x)).trans (f.norm_coe_le_norm _)
      intro x y
      change Dist.dist ((ballCut R x : ℂ) • f (ballRetract R hR x)) ((ballCut R y : ℂ) • f (ballRetract R hR y)) ≤ _
      rw [dist_eq_norm, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (h x) (h y)))

omit [MeasurableSpace V] [BorelSpace V] in
theorem ballExtend_apply (R : ℝ) (hR : 0 < R) (f : Metric.closedBall (0 : V) R →ᵇ Lam V) (x : V) :
    ballExtend R hR f x = (ballCut R x : ℂ) • f (ballRetract R hR x) := rfl

noncomputable def ballExtendOp (R : ℝ) (hR : 0 < R) :
    (Metric.closedBall (0 : V) R →ᵇ Lam V) →L[ℂ] (V →ᵇ Lam V) :=
  LinearMap.mkContinuous
    { toFun := ballExtend R hR
      map_add' := by
        intro f h
        apply BoundedContinuousFunction.ext
        intro x
        simp only [ballExtend_apply, BoundedContinuousFunction.add_apply, smul_add]
      map_smul' := by
        intro a f
        apply BoundedContinuousFunction.ext
        intro x
        simp only [ballExtend_apply, BoundedContinuousFunction.smul_apply, RingHom.id_apply]
        exact smul_comm (ballCut R x : ℂ) a (f (ballRetract R hR x)) }
    1 (fun f => by
      change ‖ballExtend R hR f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => by
        rw [ballExtend_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ballCut_nonneg R x)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ballCut_le_one R x)).trans (f.norm_coe_le_norm _))

omit [MeasurableSpace V] [BorelSpace V] in
theorem ballExtendOp_apply (R : ℝ) (hR : 0 < R) (f : Metric.closedBall (0 : V) R →ᵇ Lam V) (x : V) :
    ballExtendOp R hR f x = (ballCut R x : ℂ) • f (ballRetract R hR x) := rfl

noncomputable def localEcutOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ) (hR : 0 < R) :
    C.wLp s p →L[ℂ] (V →ᵇ Lam V) := (ballExtendOp R hR).comp (C.localEop hz R)

theorem localEcutOp_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ) (hR : 0 < R) :
    IsCompactOperator (C.localEcutOp hz R hR) := (C.localEop_compact hz R).clm_comp (ballExtendOp R hR)

theorem localEcutOp_apply {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ) (hR : 0 < R)
    (f : C.wLp s p) (hf : ∀ x, R - 1 < ‖x‖ → C.Eraw (f : C.Amb) x = 0) :
    (C.localEcutOp hz R hR f : V → Lam V) = C.Eraw (f : C.Amb) := by
  funext x
  change ballExtendOp R hR (C.localEop hz R f) x = _
  rw [ballExtendOp_apply, C.localEop_apply]
  by_cases hx : ‖x‖ ≤ R - 1
  · rw [ballCut_eq_one hx, Complex.ofReal_one, one_smul, ballRetract_apply_inside hR x (by linarith)]
  · rw [hf x (lt_of_not_ge hx)]
    by_cases hxR : ‖x‖ ≤ R
    · rw [ballRetract_apply_inside hR x hxR, hf x (lt_of_not_ge hx), smul_zero]
    · rw [ballCut_eq_zero (lt_of_not_ge hxR).le, Complex.ofReal_zero, zero_smul]

theorem Eraw_zero_of_support {R r : ℝ} (hr : ∀ (f : V → Lam V) (y : V),
    (∀ z, C.dist y z ≤ r → f z = 0) → C.Eraw f y = 0)
    {f : V → Lam V} (hf : ∀ x, R < ‖x‖ → f x = 0) :
    ∀ x, R + r < ‖x‖ → C.Eraw f x = 0 := by
  intro x hx
  apply hr
  intro z hz
  apply hf
  have h := C.dist_triangle 0 z x
  rw [C.dist_zero_left, C.dist_zero_left, C.dist_comm z x] at h
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
theorem actBCF_dist_bound (g : Q) (f : V →ᵇ Lam V) (x y : V) :
    Dist.dist (C.actRaw g f x) (C.actRaw g f y) ≤ 2 * ‖f‖ := by
  have h (x : V) : ‖C.actRaw g f x‖ ≤ ‖f‖ := by
    rw [C.pt_norm_actRaw]
    exact f.norm_coe_le_norm _
  rw [dist_eq_norm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h x) (h y))

noncomputable def actBCF (g : Q) (f : V →ᵇ Lam V) : V →ᵇ Lam V := by
  have h1 : Continuous fun q : Q × V => C.actRaw q.1 (f : V → Lam V) q.2 :=
    C.pt_continuous_actRaw f.continuous
  have h2 : Continuous fun x : V => (g,x) := continuous_const.prodMk continuous_id
  have h3 : Continuous ((fun q : Q × V => C.actRaw q.1 (f : V → Lam V) q.2) ∘ fun x : V => (g,x)) := h1.comp h2
  have hc : Continuous (C.actRaw g (f : V → Lam V)) := h3
  exact BoundedContinuousFunction.mkOfBound ⟨C.actRaw g f, hc⟩ (2 * ‖f‖) (C.actBCF_dist_bound g f)

omit [MeasurableSpace V] [BorelSpace V] in
theorem actBCF_apply (g : Q) (f : V →ᵇ Lam V) (x : V) : C.actBCF g f x = C.actRaw g f x := rfl

noncomputable def actBCFOp (g : Q) : (V →ᵇ Lam V) →L[ℂ] (V →ᵇ Lam V) :=
  LinearMap.mkContinuous
    { toFun := C.actBCF g
      map_add' := by
        intro f h
        apply BoundedContinuousFunction.ext
        intro x
        simp only [C.actBCF_apply, BoundedContinuousFunction.add_apply]
        exact congrFun (C.pt_actRaw_add g f h) x
      map_smul' := by
        intro a f
        apply BoundedContinuousFunction.ext
        intro x
        simp only [C.actBCF_apply, RingHom.id_apply, BoundedContinuousFunction.smul_apply]
        exact congrFun (C.pt_actRaw_smul g a f) x }
    1 (fun f => by
      change ‖C.actBCF g f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => by
        rw [C.actBCF_apply, C.pt_norm_actRaw]
        exact f.norm_coe_le_norm _)

omit [MeasurableSpace V] [BorelSpace V] in
theorem actBCFOp_apply (g : Q) (f : V →ᵇ Lam V) (x : V) : C.actBCFOp g f x = C.actRaw g f x := rfl

noncomputable def radialDiffOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q) :
    (V →ᵇ Lam V) →L[ℂ] C.wLp s p :=
  (C.actOp s p hz.2.2.1.le g).comp ((C.IBCFOp hz).comp (C.actBCFOp g⁻¹)) - C.IBCFOp hz

noncomputable def nearRadialDiffOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q)
    (R : ℝ) (hR : 0 < R) : C.wLp s p →L[ℂ] C.wLp s p :=
    (C.radialDiffOp hz g).comp (C.localEcutOp hz R hR)

theorem nearRadialDiffOp_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q)
    (R : ℝ) (hR : 0 < R) : IsCompactOperator (C.nearRadialDiffOp hz g R hR) :=
  (C.localEcutOp_compact hz R hR).clm_comp (C.radialDiffOp hz g)

end Chart

end Bost.Lafforgue
