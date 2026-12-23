module

public import Bost.Almost.DeRhamHilbertMultiplication
public import Bost.Almost.TwistFormula
public import Bost.Lafforgue.Poincare.EquivariantParameterWeight
public import Bost.Lafforgue.Poincare.WeilAct

@[expose] public section

noncomputable section
open Set Topology Filter MeasureTheory LinearPMap ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local instance deRhamGroupWedgeExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol

theorem zeroWeightedEquiv_coe (f : C.wLp 0 2) :
    ((C.zeroWeightedEquiv f : L2) : V → Lam V) =ᵐ[C.vol] (f.val : V → Lam V) := by
  filter_upwards [C.wEquiv_apply 0 2 f] with v hv
  change (C.wEquiv 0 2 f : V → Lam V) v = _
  simpa only [wt,zero_mul,neg_zero,Real.exp_zero,one_smul] using hv

theorem deRhamHilbertAct_coe (g : Q) (x : L2) :
    ((C.deRhamHilbertAct g x : L2) : V → Lam V) =ᵐ[C.vol] C.actRaw g (x : V → Lam V) := by
  let e := C.zeroWeightedEquiv
  let u := e.symm x
  let v := C.chartAct 0 2 g u
  have hu := C.zeroWeightedEquiv_coe u
  rw [show C.zeroWeightedEquiv u = x from e.apply_symm_apply x] at hu
  have hv : (v.val : V → Lam V) =ᵐ[C.vol] C.actRaw g (u.val : V → Lam V) := C.pt_coe_actAmb g u.val
  exact (C.zeroWeightedEquiv_coe v).trans (hv.trans (C.pt_actRaw_congr g hu.symm))

theorem hilbertRadialWedge_coe (x : L2) :
    ((C.hilbertRadialWedge x : L2) : V → Lam V) =ᵐ[C.vol] C.wedgeRaw (fderiv ℝ rhoP) (x : V → Lam V) := by
  let e := C.zeroWeightedEquiv
  let u := e.symm x
  let v := C.rhoWedgeOp 0 2 u
  have hu := C.zeroWeightedEquiv_coe u
  rw [show C.zeroWeightedEquiv u = x from e.apply_symm_apply x] at hu
  have hv := C.rhoWedgeOp_coe (s := 0) (p := 2) u
  refine (C.zeroWeightedEquiv_coe v).trans ?_
  filter_upwards [hv,hu] with y hy hy'
  exact hy.trans ((congrArg (C.wedgeField (fderiv ℝ rhoP) y) hy'.symm).trans (C.wedgeField_apply _ y _))

omit [MeasurableSpace V] [BorelSpace V] in
theorem actRaw_wedgeRaw (g : Q) (β : V → V →L[ℝ] ℝ) (f : V → Lam V) :
    C.actRaw g (C.wedgeRaw β f) =
      C.wedgeRaw (fun y => (β (g⁻¹ • y)).comp (fderiv ℝ (fun z : V => g⁻¹ • z) y)) (C.actRaw g f) := by
  unfold actRaw wedgeRaw
  rw [C.unfrm_frmT,C.unfrm_frmT,TForm.act_wedge]

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_fderiv_weightDelta (g : Q) : Continuous (fderiv ℝ (C.weightDelta g)) := by
  have h : C.weightDelta g = (fun x : V => rhoP (g⁻¹ • x)) - rhoP :=
    funext fun x => congrArg (· - rhoP x) (C.rhoCenter_eq g x)
  rw [h]
  exact (((Chart.contDiff_rhoP (V := V)).comp (C.contDiff_smul g⁻¹)).sub
    (Chart.contDiff_rhoP (V := V))).continuous_fderiv (by simp)

omit [MeasurableSpace V] [BorelSpace V] in
theorem fderiv_weightDelta_pullback (g : Q) : fderiv ℝ (C.weightDelta g) =
    (fun y => (fderiv ℝ rhoP (g⁻¹ • y)).comp (fderiv ℝ (fun z : V => g⁻¹ • z) y))-fderiv ℝ rhoP := by
  funext y
  have hfun : C.rhoCenter (g • (0 : V)) = rhoP ∘ fun z : V => g⁻¹ • z := funext (C.rhoCenter_eq g)
  change fderiv ℝ (C.rhoCenter (g • (0 : V))-rhoP) y = _
  rw [fderiv_sub ((C.differentiable_rhoCenter g) y) (differentiable_rhoP y), hfun,
    fderiv_comp y (differentiable_rhoP (g⁻¹ • y)) (C.differentiable_act g⁻¹ y)]
  rfl

def hilbertDeltaWedge (g : Q) : L2 →L[ℂ] L2 :=
  C.hilbertPointField 0 (C.wedgeField (fderiv ℝ (C.weightDelta g)))
    (C.wedgeField_continuous (C.continuous_fderiv_weightDelta g))
    (mul_nonneg (Classical.choose_spec C.wedgeField_bound).1 zero_le_two)
    (fun x => ((Classical.choose_spec C.wedgeField_bound).2 _ x).trans
      (mul_le_mul_of_nonneg_left (C.weightDelta_frame_fderiv_bound g x) (Classical.choose_spec C.wedgeField_bound).1))

theorem hilbertDeltaWedge_coe (g : Q) (x : L2) :
    ((C.hilbertDeltaWedge g x : L2) : V → Lam V) =ᵐ[C.vol]
      fun y => C.wedgeField (fderiv ℝ (C.weightDelta g)) y (x y) :=
  C.hilbertPointField_coe _ _ _ _ _ x

theorem hilbertRadialWedge_conjugate (g : Q) (x : L2) :
    C.deRhamHilbertAct g (C.hilbertRadialWedge x) =
      C.hilbertRadialWedge (C.deRhamHilbertAct g x) + C.hilbertDeltaWedge g (C.deRhamHilbertAct g x) := by
  apply Lp.ext
  let y := C.deRhamHilbertAct g x
  have h₁ := (C.deRhamHilbertAct_coe g (C.hilbertRadialWedge x)).trans
    (C.pt_actRaw_congr g (C.hilbertRadialWedge_coe x))
  rw [C.actRaw_wedgeRaw] at h₁
  let β (z : V) := (fderiv ℝ rhoP (g⁻¹ • z)).comp (fderiv ℝ (fun u : V => g⁻¹ • u) z)
  filter_upwards [h₁,C.hilbertRadialWedge_coe y,C.hilbertDeltaWedge_coe g y,C.deRhamHilbertAct_coe g x,
    Lp.coeFn_add (C.hilbertRadialWedge y) (C.hilbertDeltaWedge g y)] with v hv hR hD hy hA
  change (C.deRhamHilbertAct g (C.hilbertRadialWedge x)) v =
    (C.hilbertRadialWedge y + C.hilbertDeltaWedge g y) v
  rw [hv,hA,Pi.add_apply,hR,hD,C.fderiv_weightDelta_pullback,C.wedgeField_sub]
  rw [← C.wedgeField_apply β v,← C.wedgeField_apply (fderiv ℝ rhoP) v]
  change C.wedgeField β v (C.actRaw g (x : V → Lam V) v) =
    C.wedgeField (fderiv ℝ rhoP) v (y v)+(C.wedgeField β v-C.wedgeField (fderiv ℝ rhoP) v) (y v)
  rw [← hy,_root_.sub_apply]
  abel

end Bost.Lafforgue.Chart
