module

public import Bost.Lafforgue.Poincare.EquivariantWeightMultiplier
public import Bost.Lafforgue.Poincare.EquivariantWedge
public import Bost.Lafforgue.Poincare.EquivariantWeightGeo

@[expose] public section

noncomputable section
open Set ContinuousLinearMap MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue


variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

abbrev rhoExp (a : ℝ) (x : V) : ℝ := Real.exp (a * rhoP x)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_rhoExp (a : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rhoExp (V := V) a) :=
  (contDiff_const.mul (Chart.contDiff_rhoP (V := V))).exp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem fderiv_rhoExp (a : ℝ) (x : V) : fderiv ℝ (rhoExp a) x = Real.exp (a*rhoP x) • (a • fderiv ℝ rhoP x) := by
  rw [show rhoExp a = fun y : V => Real.exp (a*rhoP y) from rfl,fderiv_exp
    ((Chart.differentiable_rhoP (V := V) x).const_mul a),fderiv_const_mul (Chart.differentiable_rhoP (V := V) x) a]

abbrev rhoWedgeForm (ω : TForm V) : TForm V := TForm.wedge (fderiv ℝ rhoP) ω

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedge_field_smul_fun (r : V → ℝ) (β : V → V →L[ℝ] ℝ) (ω : TForm V) :
    TForm.wedge (fun x => r x • β x) ω = TForm.smulFun r (TForm.wedge β ω) := by
  funext k x
  cases k with
  | zero => exact (smul_zero (A := Alt V 0) (r x)).symm
  | succ k =>
    change wedge1 (r x • β x) (ω k x) = r x • wedge1 (β x) (ω k x)
    rw [wedge1_eq_wa,wedge1_eq_wa]
    have h : (r x • β x).smulRight (ω k x) = r x • (β x).smulRight (ω k x) := by
      ext v : 1
      simp only [ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,mul_smul]
    rw [h,map_smul]

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoExpForm_derivative (a : ℝ) (ω : TForm V) (hω : ω.Smooth) :
    (TForm.smulFun (rhoExp a) ω).d = TForm.smulFun (rhoExp a) (ω.d+a • rhoWedgeForm ω) := by
  have he : fderiv ℝ (rhoExp (V := V) a) = fun x => rhoExp a x • (a • fderiv ℝ rhoP x) := funext (fderiv_rhoExp a)
  have hwa : TForm.wedge (fun x : V => a • fderiv ℝ rhoP x) ω = a • rhoWedgeForm ω :=
    wedge_field_smul_fun (fun _ => a) (fderiv ℝ rhoP) ω
  rw [TForm.d_smulFun ((contDiff_rhoExp a).of_le (by simp)) hω,he,wedge_field_smul_fun,hwa,TForm.smulFun_add]
  exact add_comm _ _

namespace Chart

variable {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoDerivative_frame_bound (x : V) : ‖(fderiv ℝ rhoP x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ 1 := by
  have h : (fderiv ℝ rhoP x).comp ((C.frame x).symm : V →L[ℝ] V) = innerSL ℝ (C.rhoGradient 0 x) :=
    ContinuousLinearMap.ext fun v => C.frame_rhoP_gradient x v
  rw [h,innerSL_apply_norm]
  exact C.rhoGradient_norm_le 0 x

def rhoWedgeOp (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : C.wLp s p →L[ℂ] C.wLp s p :=
  C.wedgeMulOp (fderiv ℝ rhoP) ((Chart.contDiff_rhoP (V := V)).continuous_fderiv (by simp)) zero_le_one C.rhoDerivative_frame_bound

theorem rhoWedgeOp_test {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ω : TForm V) (hω : ω.IsTest) (f : C.wLp s p) (hf : (f : C.Amb) = C.ambOf (C.frmT ω)) :
    (C.rhoWedgeOp s p f : C.Amb) = C.ambOf (C.frmT (rhoWedgeForm ω)) := by
  unfold rhoWedgeOp
  refine (C.wedgeMulOp_ambOf _ _ _ _ _ (C.pt_isTest_continuous ω hω) hf).trans ?_
  exact congrArg C.ambOf (by rw [wedgeRaw,C.unfrm_frmT])

end Chart
end Bost.Lafforgue
