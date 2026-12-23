module

public import Bost.Almost.DeRhamSmoothMultiplier
public import Bost.Almost.DeRhamHilbertContraction
public import Bost.Lafforgue.Poincare.WeilFubini

@[expose] public section

noncomputable section
open Set Topology MeasureTheory LinearPMap ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local instance deRhamCutoffExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance deRhamCutoffInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance deRhamCutoffComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

def compactlySupportedRealMultiplier (f : V → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hK : HasCompactSupport f) : C.SmoothRealMultiplier := by
  let d (x : V) := (fderiv ℝ f x).comp ((C.frame x).symm : V →L[ℝ] V)
  have hd : Continuous d := Continuous.clm_comp (hf.continuous_fderiv (by simp)) C.sch_continuous_frame_symm
  have hdK : HasCompactSupport d := (hK.fderiv (𝕜 := ℝ)).mono fun x hx => by
    by_contra hz
    have hz' : fderiv ℝ f x = 0 := by
      by_contra hn
      exact hz hn
    exact hx (by simp only [d,hz',zero_comp])
  let B := Classical.choose (hf.continuous.bounded_above_of_compact_support hK)
  let D := Classical.choose (hd.bounded_above_of_compact_support hdK)
  exact ⟨f,hf,max B 0,max D 0,le_max_right _ _,le_max_right _ _,
    fun x => (Classical.choose_spec (hf.continuous.bounded_above_of_compact_support hK) x).trans (le_max_left _ _),
    fun x => (Classical.choose_spec (hd.bounded_above_of_compact_support hdK) x).trans (le_max_left _ _)⟩

def smoothHilbertCutoff (R : ℝ) (hR : 0 < R) : C.SmoothRealMultiplier :=
  C.compactlySupportedRealMultiplier (GraphCutoff.cut R) (GraphCutoff.contDiff_cut R)
    (GraphCutoff.hasCompactSupport_cut hR.ne')

omit [MeasurableSpace V] [BorelSpace V] in
theorem smoothHilbertCutoff_one {R : ℝ} (hR : 0 < R) (x : V) (hx : ‖x‖ ≤ R) :
    (C.smoothHilbertCutoff R hR).f x = 1 := GraphCutoff.cut_eq_one hR hx

omit [MeasurableSpace V] [BorelSpace V] in
theorem smoothHilbertCutoff_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (C.smoothHilbertCutoff R hR).f := GraphCutoff.hasCompactSupport_cut hR.ne'

theorem twistedRestrictBall_coe (s R : ℝ) (x : L2) :
    ((C.twistedRestrictBall s R x : L2) : V → Lam V) =ᵐ[C.vol] restrictRaw R (x : V → Lam V) := by
  let e := C.twistLpEquiv s
  let u := e.symm x
  let z := C.restrictWOp R u
  have hx := C.twistLpEquiv_coe s u
  rw [show C.twistLpEquiv s u = x from e.apply_symm_apply x] at hx
  filter_upwards [C.twistLpEquiv_coe s z,hx,C.restrictWOp_coe R u] with v hv hu hz
  change (e z : V → Lam V) v = _
  rw [hv]
  by_cases hvR : ‖v‖ ≤ R
  · rw [restrictRaw_in _ hvR, hu]
    change ((Real.exp (-(s*rhoP v)):ℝ):ℂ) • z.val v = ((Real.exp (-(s*rhoP v)):ℝ):ℂ) • u.val v
    rw [hz,restrictRaw_in _ hvR]
  · rw [restrictRaw_out _ (lt_of_not_ge hvR)]
    change ((Real.exp (-(s*rhoP v)):ℝ):ℂ) • z.val v = 0
    rw [hz,restrictRaw_out _ (lt_of_not_ge hvR),smul_zero]

theorem twistedRestrictBall_selfAdjoint (s R : ℝ) : IsSelfAdjoint (C.twistedRestrictBall s R) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [C.twistedRestrictBall_coe s R x,C.twistedRestrictBall_coe s R y] with v hx hy
  change ⟪(C.twistedRestrictBall s R x) v,y v⟫_ℂ = ⟪x v,(C.twistedRestrictBall s R y) v⟫_ℂ
  rw [hx,hy]
  by_cases h : ‖v‖ ≤ R
  · rw [restrictRaw_in _ h,restrictRaw_in _ h]
  · rw [restrictRaw_out _ (lt_of_not_ge h),restrictRaw_out _ (lt_of_not_ge h),inner_zero_left,inner_zero_right]

theorem smoothWedgeHilbertOp_coe (m : C.SmoothRealMultiplier) (s : ℝ) (x : L2) :
    ((C.smoothWedgeHilbertOp m s x : L2) : V → Lam V) =ᵐ[C.vol]
      fun v => C.wedgeField (fderiv ℝ m.f) v (x v) :=
  C.hilbertPointField_coe s (C.wedgeField (fderiv ℝ m.f)) _ _ _ x

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeField_eq_zero_of_fderiv {f : V → V →L[ℝ] ℝ} {v : V} (h : f v = 0) : C.wedgeField f v = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  let η := C.unfrm (fun _ => x)
  have he (k : ℕ) : TForm.wedge f η k v = 0 := by
    cases k with
    | zero => rfl
    | succ k => exact (congrArg (fun z => wedge1 z (η k v)) h).trans (wedge1_zero_left k _)
  change C.frmT (TForm.wedge f η) v = 0
  rw [frmT,← WithLp.toLp_zero]
  congr 1
  funext k
  rw [frm,he,pt_zero_comp,_root_.map_zero]
  rfl

theorem smoothScalarHilbertOp_mul_restrict (m : C.SmoothRealMultiplier) (s R : ℝ)
    (h : tsupport m.f ⊆ Metric.closedBall (0 : V) R) :
    C.smoothScalarHilbertOp m s * C.twistedRestrictBall s R = C.smoothScalarHilbertOp m s := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  let N := C.twistedRestrictBall s R
  filter_upwards [C.smoothScalarHilbertOp_coe m s (N x),C.smoothScalarHilbertOp_coe m s x,
    C.twistedRestrictBall_coe s R x] with v hx hy hz
  change (C.smoothScalarHilbertOp m s (N x)) v = (C.smoothScalarHilbertOp m s x) v
  rw [hx,hy,hz]
  by_cases hr : ‖v‖ ≤ R
  · rw [restrictRaw_in _ hr]
  · have hv : m.f v = 0 := image_eq_zero_of_notMem_tsupport (fun hv => hr (mem_closedBall_zero_iff.mp (h hv)))
    rw [hv,Complex.ofReal_zero,zero_smul,zero_smul]

theorem smoothWedgeHilbertOp_mul_restrict (m : C.SmoothRealMultiplier) (s R : ℝ)
    (h : tsupport m.f ⊆ Metric.closedBall (0 : V) R) :
    C.smoothWedgeHilbertOp m s * C.twistedRestrictBall s R = C.smoothWedgeHilbertOp m s := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  let N := C.twistedRestrictBall s R
  filter_upwards [C.smoothWedgeHilbertOp_coe m s (N x),C.smoothWedgeHilbertOp_coe m s x,
    C.twistedRestrictBall_coe s R x] with v hx hy hz
  change (C.smoothWedgeHilbertOp m s (N x)) v = (C.smoothWedgeHilbertOp m s x) v
  rw [hx,hy,hz]
  by_cases hr : ‖v‖ ≤ R
  · rw [restrictRaw_in _ hr]
  · have hv : fderiv ℝ m.f v = 0 := fderiv_of_notMem_tsupport ℝ (fun hv => hr (mem_closedBall_zero_iff.mp (h hv)))
    rw [C.wedgeField_eq_zero_of_fderiv hv]
    rfl

end Bost.Lafforgue.Chart
