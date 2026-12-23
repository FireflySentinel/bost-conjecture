module

public import Bost.Lafforgue.Poincare.EquivariantRaw
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.MetricSpace.Equicontinuity

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem local_integral_norm_bound (K : Set (ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, C.region z.1 z.2) (R r : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ∀ f : V → Lam V,
      MemLp (fun A => wt z.1 A • f A) z.2 C.vol → ∀ y : V, ‖y‖ ≤ R →
      ∫ w in {w | C.dist y w ≤ r}, ‖f w‖ ∂C.vol ≤
        M * (eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol).toReal := by
  obtain ⟨S,hS⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  let B : ℝ≥0∞ := ENNReal.ofReal (Real.exp (S * (R + |r|))) * max 1 (C.vol {w | ‖w‖ ≤ R + |r|})
  have hB : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (max_lt ENNReal.one_lt_top (C.vol_normBall_ne_top _).lt_top).ne
  refine ⟨B.toReal, ENNReal.toReal_nonneg, fun z hz f hf y hy => ?_⟩
  have h := C.ofReal_integral_norm_le_of_memLp_wt (hKr z hz).1.le (hKr z hz).2.1
    (by simpa [Real.norm_eq_abs] using hS z hz) hf (B := {w | C.dist y w ≤ r}) (R := R + |r|)
    (fun w hw => by
      have h1 := C.dist_triangle 0 y w
      rw [C.dist_zero_left, C.dist_zero_left] at h1
      show ‖w‖ ≤ R + |r|
      linarith [show C.dist y w ≤ r from hw, le_abs_self r])
  have h' : ENNReal.ofReal (∫ w in {w | C.dist y w ≤ r}, ‖f w‖ ∂C.vol) ≤
      B * eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol := by simpa [B,mul_assoc] using h
  exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hB hf.eLpNorm_ne_top)).1 h' |>.trans_eq
    (ENNReal.toReal_mul)

theorem Eraw_on_ball_bound (K : Set (ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, C.region z.1 z.2) (R : ℝ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ z ∈ K, ∀ f : V → Lam V,
      MemLp (fun A => wt z.1 A • f A) z.2 C.vol → ∀ y : V, ‖y‖ ≤ R →
      ‖C.Eraw f y‖ ≤ M * (eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol).toReal ∧
      ∀ y', C.dist y y' ≤ 1 → ‖C.Eraw f y - C.Eraw f y'‖ ≤
        L * C.dist y y' * (eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol).toReal := by
  obtain ⟨c,r,hc⟩ := C.Eraw_local
  obtain ⟨cl,rl,hcl⟩ := C.Eraw_lipschitz
  obtain ⟨M,hM,hMb⟩ := C.local_integral_norm_bound K hK hKr R r
  obtain ⟨L,hL,hLb⟩ := C.local_integral_norm_bound K hK hKr R rl
  refine ⟨|c| * M, |cl| * L, by positivity, by positivity, fun z hz f hf y hy => ?_⟩
  let F := (eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol).toReal
  have hfl := C.locallyIntegrable_of_memLp_wt (hKr z hz).1.le (hKr z hz).2.1 hf
  constructor
  · calc ‖C.Eraw f y‖ ≤ c * ∫ w in {w | C.dist y w ≤ r}, ‖f w‖ ∂C.vol := hc f hfl y
      _ ≤ |c| * ∫ w in {w | C.dist y w ≤ r}, ‖f w‖ ∂C.vol :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (integral_nonneg fun _ => norm_nonneg _)
      _ ≤ |c| * (M * F) := mul_le_mul_of_nonneg_left (hMb z hz f hf y hy) (abs_nonneg _)
      _ = _ := by ring
  · intro y' hy'
    calc ‖C.Eraw f y - C.Eraw f y'‖ ≤ cl * C.dist y y' * ∫ w in {w | C.dist y w ≤ rl}, ‖f w‖ ∂C.vol :=
          hcl f hfl y y' hy'
      _ ≤ |cl| * C.dist y y' * ∫ w in {w | C.dist y w ≤ rl}, ‖f w‖ ∂C.vol :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self cl) (C.sch_dist_nonneg _ _))
          (integral_nonneg fun _ => norm_nonneg _)
      _ ≤ |cl| * C.dist y y' * (L * F) :=
        mul_le_mul_of_nonneg_left (hLb z hz f hf y hy) (mul_nonneg (abs_nonneg _) (C.sch_dist_nonneg _ _))
      _ = _ := by ring

noncomputable def localEvalue {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (R : ℝ)
    (f : C.wLp s p) : (Metric.closedBall (0 : V) R) →ᵇ Lam V := by
  letI : CompactSpace (Metric.closedBall (0 : V) R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact BoundedContinuousFunction.mkOfCompact ⟨fun y : Metric.closedBall (0 : V) R => C.Eraw (f : C.Amb) y,
    (C.continuous_Eraw (C.locallyIntegrable_of_memLp_wt Fact.out hp f.2)).comp continuous_subtype_val⟩

theorem localEvalue_apply {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (R : ℝ)
    (f : C.wLp s p) (y : Metric.closedBall (0 : V) R) : C.localEvalue hp R f y = C.Eraw (f : C.Amb) y := rfl

noncomputable def localELin {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (R : ℝ) :
    C.wLp s p →ₗ[ℂ] ((Metric.closedBall (0 : V) R) →ᵇ Lam V) where
  toFun := C.localEvalue hp R
  map_add' f g := by
    ext y
    simp only [C.localEvalue_apply, BoundedContinuousFunction.add_apply]
    have hae := AEEqFun.coeFn_add (f : C.Amb) (g : C.Amb)
    rw [Submodule.coe_add, C.Eraw_congr_ae hae]
    have h := C.sch_Eloc_unfrm_add_local
      (C.locallyIntegrable_of_memLp_wt Fact.out hp f.2) (C.locallyIntegrable_of_memLp_wt Fact.out hp g.2)
    simp only [Eraw, h, C.pt_frmT_add, Pi.add_apply]
  map_smul' a f := by
    ext y
    simp only [RingHom.id_apply, C.localEvalue_apply, BoundedContinuousFunction.smul_apply]
    rw [Submodule.coe_smul, C.Eraw_congr_ae (AEEqFun.coeFn_smul a (f : C.Amb)), C.Eraw_smul]
    rfl

noncomputable def localEop {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ) :
    C.wLp s p →L[ℂ] ((Metric.closedBall (0 : V) R) →ᵇ Lam V) :=
  (C.localELin hz.2.1 R).mkContinuousOfExistsBound (by
    obtain ⟨M,L,hM,hL,hb⟩ := C.Eraw_on_ball_bound {(s,p)} isCompact_singleton
      (fun z hz' => by rw [Set.mem_singleton_iff.1 hz']; exact hz) R
    refine ⟨M,fun f => (BoundedContinuousFunction.norm_le (by positivity)).2 fun y => ?_⟩
    have h := (hb (s,p) rfl (f : C.Amb) f.2 y (mem_closedBall_zero_iff.mp y.2)).1
    change ‖C.Eraw (f : C.Amb) y‖ ≤ M * ‖f‖
    exact h.trans_eq (congrArg (fun x : ℝ => M*x) (C.norm_wLp s p f).symm))

theorem localEop_apply {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ)
    (f : C.wLp s p) (y : Metric.closedBall (0 : V) R) : C.localEop hz R f y = C.Eraw (f : C.Amb) y := rfl

theorem localEop_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (R : ℝ) :
    IsCompactOperator (C.localEop hz R) := by
  let : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V + 1) => Fib V k))
  let : ProperSpace (Lam V) := FiniteDimensional.proper ℂ (Lam V)
  obtain ⟨M,L,hM,hL,hb⟩ := C.Eraw_on_ball_bound {(s,p)} isCompact_singleton
    (fun z hz' => by rw [Set.mem_singleton_iff.1 hz']; exact hz) R
  let A := C.localEop hz R '' Metric.closedBall (0 : C.wLp s p) 1
  have hA : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : Lam V) M)
      (isCompact_closedBall 0 M) A ?_ ?_
    · rintro f y ⟨u,hu,rfl⟩
      rw [mem_closedBall_zero_iff, C.localEop_apply]
      have h := (hb (s,p) rfl (u : C.Amb) u.2 y (mem_closedBall_zero_iff.mp y.2)).1
      exact h.trans (by rw [← C.norm_wLp s p u]; simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) hM)
    · intro y
      have hcont : Continuous fun y' : Metric.closedBall (0 : V) R => C.dist y y' :=
        C.continuous_dist_right y |>.comp continuous_subtype_val
      have h0 : Tendsto (fun y' : Metric.closedBall (0 : V) R => C.dist y y') (𝓝 y) (𝓝 0) := by
        simpa only [C.dist_self] using hcont.tendsto y
      refine Metric.equicontinuousAt_of_continuity_modulus (fun y' : Metric.closedBall (0 : V) R => L * C.dist y y') ?_
        (fun f : A => (f.1 : Metric.closedBall (0 : V) R → Lam V)) ?_
      · simpa only [mul_zero] using h0.const_mul L
      · filter_upwards [h0.eventually (Iic_mem_nhds one_pos)] with y' hy' f
        obtain ⟨_, ⟨u,hu,rfl⟩⟩ := f
        rw [dist_eq_norm]
        change ‖C.Eraw (u : C.Amb) y - C.Eraw (u : C.Amb) y'‖ ≤ L * C.dist y y'
        have h := (hb (s,p) rfl (u : C.Amb) u.2 y (mem_closedBall_zero_iff.mp y.2)).2 y' hy'
        refine h.trans ?_
        rw [← C.norm_wLp s p u]
        exact mul_le_of_le_one_right (mul_nonneg hL (C.sch_dist_nonneg _ _)) (mem_closedBall_zero_iff.mp hu)
  refine ⟨closure A,hA,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : C.wLp s p) one_pos] with f hf
  exact subset_closure ⟨f,hf,rfl⟩

end Chart

end Bost.Lafforgue
