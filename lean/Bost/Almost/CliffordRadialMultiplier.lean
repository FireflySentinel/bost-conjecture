module

public import Bost.Almost.CliffordRadial
public import Bost.Almost.DiracCliffordDifferential
public import Bost.Almost.DeRhamGroupWedge
public import Bost.Almost.UntwistedDirac

@[expose] public noncomputable section

open Bost.Lafforgue.Dirac ContinuousLinearMap MeasureTheory
open scoped ENNReal InnerProductSpace ZeroAtInfty

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "L2" => Lp (Lam V) 2 C.vol
local instance radialMultiplierExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance radialMultiplierInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance radialMultiplierComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local instance radialMultiplierLamInner : InnerProductSpace ℂ (Lam V) := Dirac.instInnerProductSpaceLam
local instance radialMultiplierLamComplete : CompleteSpace (Lam V) := Dirac.instCompleteSpaceLam

def radialCliffordMultiplier : L2 →L[ℂ] L2 :=
  C.hilbertPointField 0 (fun x => (cliffordRadial x).val)
    (continuous_subtype_val.comp continuous_cliffordRadial) zero_le_one cliffordRadial_norm_le

theorem radialCliffordMultiplier_coe (u : L2) :
    ((C.radialCliffordMultiplier u : L2) : V → Lam V) =ᵐ[C.vol]
      fun x => cliff (cliffordRadialVector x) (u x) :=
  C.hilbertPointField_coe _ _ _ _ _ u

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialWedgeField_eq_extC (x : V) :
    C.wedgeField (fderiv ℝ rhoP) x = extC (cliffordRadialVector x) := by
  rw [C.wedgeField_extC]
  congr 1
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left]
  have h := (InnerProductSpace.toDual ℝ V).apply_symm_apply (fderiv ℝ rhoP x)
  exact (congrArg (fun L : V →L[ℝ] ℝ => L ((C.frame x).symm v)) h).trans
    ((C.frame_rhoP_gradient x v).trans (congrArg (fun w : V => ⟪w,v⟫_ℝ) (C.rhoGradient_zero x)))

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialWedgeDerivative_norm_le (x : V) :
    ‖(fderiv ℝ rhoP x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ 1 := by
  have h : (fderiv ℝ rhoP x).comp ((C.frame x).symm : V →L[ℝ] V) =
      innerSL ℝ (cliffordRadialVector x) := ContinuousLinearMap.ext fun v => by
    exact (C.frame_rhoP_gradient x v).trans (congrArg (fun w : V => ⟪w,v⟫_ℝ) (C.rhoGradient_zero x))
  rw [h,innerSL_apply_norm,cliffordRadialVector,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (radialRho_pos x).le),inv_mul_eq_div,
    div_le_one (radialRho_pos x)]
  unfold rhoP
  exact Real.le_sqrt_of_sq_le (by linarith)

def radialWedgeBound : ℝ := Classical.choose C.wedgeField_bound

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialWedgeBound_nonneg : 0 ≤ (radialWedgeBound C) :=
  (Classical.choose_spec C.wedgeField_bound).1

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialWedgeField_bound (x : V) : ‖C.wedgeField (fderiv ℝ rhoP) x‖ ≤ (radialWedgeBound C) :=
  ((Classical.choose_spec C.wedgeField_bound).2 _ x).trans
    (mul_le_of_le_one_right (radialWedgeBound_nonneg C) ((radialWedgeDerivative_norm_le C) x))

theorem hilbertRadialWedge_eq_pointField :
    C.hilbertRadialWedge =
      C.hilbertPointField 0 (C.wedgeField (fderiv ℝ rhoP))
        (C.wedgeField_continuous (Chart.contDiff_rhoP.continuous_fderiv (by simp)))
        (radialWedgeBound_nonneg C) (radialWedgeField_bound C) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [C.hilbertRadialWedge_coe u,C.hilbertPointField_coe 0 (C.wedgeField (fderiv ℝ rhoP))
    (C.wedgeField_continuous (Chart.contDiff_rhoP.continuous_fderiv (by simp)))
    (radialWedgeBound_nonneg C) (radialWedgeField_bound C) u] with x hx hy
  exact hx.trans ((C.wedgeField_apply _ x _).symm.trans hy.symm)

theorem hilbertRadialWedge_star_coe (u : L2) :
    (((star C.hilbertRadialWedge : L2 →L[ℂ] L2) u : L2) : V → Lam V) =ᵐ[C.vol]
      fun x => (star (extC (cliffordRadialVector x))) (u x) := by
  let P := C.wedgeField (fderiv ℝ rhoP)
  let hP : Continuous P := C.wedgeField_continuous (Chart.contDiff_rhoP.continuous_fderiv (by simp))
  have he := (congrArg star (C.hilbertRadialWedge_eq_pointField)).trans
    (C.hilbertPointField_star 0 P hP (radialWedgeBound_nonneg C) (radialWedgeField_bound C))
  let A := ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=Lam V) (F:=Lam V)
  have hh := C.hilbertPointField_coe 0 (fun x => star (P x))
    (A.continuous.comp hP) (radialWedgeBound_nonneg C)
    (fun x => (A.norm_map (P x)).le.trans (radialWedgeField_bound C x)) u
  have hEq : (star C.hilbertRadialWedge : L2 →L[ℂ] L2) u = _ := DFunLike.congr_fun he u
  have hF : (((star C.hilbertRadialWedge : L2 →L[ℂ] L2) u : L2) : V → Lam V) =ᵐ[C.vol] _ :=
    Filter.Eventually.of_forall (congrFun (congrArg (fun x : L2 => (x : V → Lam V)) hEq))
  exact hF.trans (hh.trans (.of_forall fun x => congrArg (fun A : Lam V →L[ℂ] Lam V => (star A) (u x))
      (C.radialWedgeField_eq_extC x)))

theorem radialCliffordMultiplier_eq_wedge_add_adjoint :
    C.radialCliffordMultiplier = C.hilbertRadialWedge + star C.hilbertRadialWedge := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [C.radialCliffordMultiplier_coe u,C.hilbertRadialWedge_coe u,
    C.hilbertRadialWedge_star_coe u,Lp.coeFn_add (C.hilbertRadialWedge u) ((star C.hilbertRadialWedge) u)] with x hx hw ha hsum
  change (C.radialCliffordMultiplier u) x = (C.hilbertRadialWedge u + (star C.hilbertRadialWedge) u) x
  rw [hx,hsum,Pi.add_apply,hw,ha,← C.wedgeField_apply,C.radialWedgeField_eq_extC]
  rfl

private theorem selfAdjoint_of_eq_add_star {R : Type*} [AddCommMonoid R] [StarAddMonoid R]
    (A B : R) (h : A=B+star B) : IsSelfAdjoint A := h.symm ▸ IsSelfAdjoint.add_star_self B

theorem radialCliffordMultiplier_selfAdjoint : IsSelfAdjoint C.radialCliffordMultiplier :=
  selfAdjoint_of_eq_add_star C.radialCliffordMultiplier C.hilbertRadialWedge
    C.radialCliffordMultiplier_eq_wedge_add_adjoint

private theorem star_real_smul_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (t : ℝ) (W : H →L[ℂ] H) : (t:ℂ) • W + star ((t:ℂ) • W) = (t:ℂ) • (W+star W) := by
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,smul_add]

theorem unweightedDiracPerturbation_radialClifford (t : ℝ) :
    C.unweightedDiracPerturbation (s:=t) + star (C.unweightedDiracPerturbation (s:=t)) =
      (t:ℂ) • C.radialCliffordMultiplier :=
  (star_real_smul_add t C.hilbertRadialWedge).trans
    (congrArg (fun T : L2 →L[ℂ] L2 => (t:ℂ) • T) C.radialCliffordMultiplier_eq_wedge_add_adjoint.symm)

end Bost.Lafforgue.Chart
