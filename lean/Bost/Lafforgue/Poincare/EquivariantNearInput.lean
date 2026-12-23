module

public import Bost.Lafforgue.Poincare.EquivariantNearCutoff
public import Bost.Lafforgue.Poincare.Theta

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

open Classical in
noncomputable def restrictRaw (R : ℝ) (f : V → Lam V) : V → Lam V :=
  (Metric.closedBall (0 : V) R).indicator f

omit [MeasurableSpace V] [BorelSpace V] in
theorem restrictRaw_in {R : ℝ} (f : V → Lam V) {x : V} (hx : ‖x‖ ≤ R) : restrictRaw R f x = f x :=
  Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hx) f

omit [MeasurableSpace V] [BorelSpace V] in
theorem restrictRaw_out {R : ℝ} (f : V → Lam V) {x : V} (hx : R < ‖x‖) : restrictRaw R f x = 0 :=
  Set.indicator_of_notMem (fun h => hx.not_ge (mem_closedBall_zero_iff.mp h)) f

theorem restrictRaw_mem {s : ℝ} {p : ℝ≥0∞} (R : ℝ) {f : V → Lam V}
    (hf : MemLp (fun x => wt s x • f x) p C.vol) : MemLp (fun x => wt s x • restrictRaw R f x) p C.vol := by
  have he : (fun x => wt s x • restrictRaw R f x) = (Metric.closedBall (0 : V) R).indicator (fun x => wt s x • f x) := by
    funext x
    by_cases hx : ‖x‖ ≤ R
    · rw [restrictRaw_in f hx, Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hx)]
    · rw [restrictRaw_out f (lt_of_not_ge hx), Set.indicator_of_notMem (fun h => hx (mem_closedBall_zero_iff.mp h)), smul_zero]
  rw [he]
  exact hf.indicator (Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)

noncomputable def restrictWLin {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (R : ℝ) : C.wLp s p →ₗ[ℂ] C.wLp s p where
  toFun f := ⟨C.ambOf (restrictRaw R (f : C.Amb)), C.p336_ambOf_mem_of_memLp (C.restrictRaw_mem R f.2)⟩
  map_add' f g := by
    apply Subtype.ext
    change C.ambOf (restrictRaw R (((f+g : C.wLp s p) : C.Amb) : V → Lam V)) =
      C.ambOf (restrictRaw R (f : C.Amb)) + C.ambOf (restrictRaw R (g : C.Amb))
    have hm (v : C.wLp s p) := C.p336_aesm_of_memLp_wt (C.restrictRaw_mem R v.2)
    rw [← C.pt_ambOf_add (hm f) (hm g)]
    apply C.pt_ambOf_congr (hm (f+g))
    rw [Submodule.coe_add]
    filter_upwards [AEEqFun.coeFn_add (f : C.Amb) (g : C.Amb)] with x hx
    by_cases hr : ‖x‖ ≤ R
    · simp only [Pi.add_apply, restrictRaw_in _ hr, hx]
    · simp only [Pi.add_apply, restrictRaw_out _ (lt_of_not_ge hr), add_zero]
  map_smul' a f := by
    apply Subtype.ext
    change C.ambOf (restrictRaw R (((a • f : C.wLp s p) : C.Amb) : V → Lam V)) =
      a • C.ambOf (restrictRaw R (f : C.Amb))
    have hm (v : C.wLp s p) := C.p336_aesm_of_memLp_wt (C.restrictRaw_mem R v.2)
    rw [← C.pt_ambOf_smul a (hm f)]
    apply C.pt_ambOf_congr (hm (a • f))
    rw [Submodule.coe_smul]
    filter_upwards [AEEqFun.coeFn_smul a (f : C.Amb)] with x hx
    by_cases hr : ‖x‖ ≤ R
    · simp only [Pi.smul_apply, restrictRaw_in _ hr, hx]
    · simp only [Pi.smul_apply, restrictRaw_out _ (lt_of_not_ge hr), smul_zero]

theorem restrictWLin_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (R : ℝ) (f : C.wLp s p) :
    (((C.restrictWLin R f : C.wLp s p) : C.Amb) : V → Lam V) =ᵐ[C.vol] restrictRaw R (f : C.Amb) :=
  C.pt_coe_ambOf (C.p336_aesm_of_memLp_wt (C.restrictRaw_mem R f.2))

noncomputable def restrictWOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (R : ℝ) : C.wLp s p →L[ℂ] C.wLp s p :=
  (C.restrictWLin R).mkContinuous 1 (by
    intro f
    apply C.th_norm_le_of_ae f (C.restrictWLin R f) zero_le_one
    filter_upwards [C.restrictWLin_coe R f] with x hx
    rw [hx, one_mul]
    by_cases hr : ‖x‖ ≤ R
    · rw [restrictRaw_in _ hr]
    · rw [restrictRaw_out _ (lt_of_not_ge hr), smul_zero, norm_zero]
      exact norm_nonneg _)

theorem restrictWOp_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (R : ℝ) (f : C.wLp s p) :
    (((C.restrictWOp R f : C.wLp s p) : C.Amb) : V → Lam V) =ᵐ[C.vol] restrictRaw R (f : C.Amb) :=
  C.restrictWLin_coe R f

theorem restrictWOp_compl_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (R : ℝ) (f : C.wLp s p) :
    (((f - C.restrictWOp R f : C.wLp s p) : C.Amb) : V → Lam V) =ᵐ[C.vol]
      ((f : C.Amb) : V → Lam V) - restrictRaw R (f : C.Amb) := by
  rw [Submodule.coe_sub]
  filter_upwards [AEEqFun.coeFn_sub (f : C.Amb) ((C.restrictWOp R f : C.wLp s p) : C.Amb), C.restrictWOp_coe R f] with x hx hxr
  rw [hx, Pi.sub_apply, Pi.sub_apply, hxr]

theorem restrictWOp_compl_norm {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (R : ℝ) (f : C.wLp s p) :
    ‖f - C.restrictWOp R f‖ ≤ ‖f‖ := by
  rw [← one_mul ‖f‖]
  apply C.th_norm_le_of_ae f (f - C.restrictWOp R f) zero_le_one
  filter_upwards [C.restrictWOp_compl_coe R f] with x hx
  rw [hx, Pi.sub_apply, one_mul]
  by_cases hr : ‖x‖ ≤ R
  · rw [restrictRaw_in _ hr, sub_self, smul_zero, norm_zero]
    exact norm_nonneg _
  · rw [restrictRaw_out _ (lt_of_not_ge hr), sub_zero]

private theorem Eraw_restrictRaw_support (R : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ (f : V → Lam V) (x : V), T-1 < ‖x‖ → C.Eraw (restrictRaw R f) x = 0 := by
  obtain ⟨r,hr⟩ := C.Eraw_propagation
  let T := |R| + |r| + 1
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T,hT,fun f x hx => ?_⟩
  apply C.Eraw_zero_of_support hr (fun z hz' => restrictRaw_out _ hz') x
  dsimp [T] at hx
  linarith [le_abs_self R,le_abs_self r]

theorem localEcutOp_restrict {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (R : ℝ) : ∃ T : ℝ, ∃ hT : 0 < T, ∀ f : C.wLp s p,
      (C.localEcutOp hz T hT (C.restrictWOp R f) : V → Lam V) = C.Eraw (restrictRaw R (f : C.Amb)) := by
  obtain ⟨T,hT,hzero⟩ := C.Eraw_restrictRaw_support R
  refine ⟨T,hT,fun f => ?_⟩
  let u := C.restrictWOp R f
  have he : C.Eraw (u : C.Amb) = C.Eraw (restrictRaw R (f : C.Amb)) :=
    C.Eraw_congr_ae (C.restrictWOp_coe R f)
  have hcut (x : V) (hx : T-1 < ‖x‖) : C.Eraw (u : C.Amb) x = 0 :=
    (congrFun he x).trans (hzero _ x hx)
  exact (C.localEcutOp_apply hz T hT u hcut).trans he

end Chart

end Bost.Lafforgue
