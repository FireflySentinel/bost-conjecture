module

public import Bost.Almost.CliffordRadial
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem radialRho_one_le (x : V) : 1 ≤ rhoP x := by
  unfold rhoP
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])

omit [InnerProductSpace ℝ V] in
theorem radialRho_norm_le (x : V) : ‖x‖ ≤ rhoP x := by
  unfold rhoP
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem fderiv_cliffordRadialVector_apply (x v : V) :
    fderiv ℝ (cliffordRadialVector (V:=V)) x v =
      (rhoP x)⁻¹ • v - (((rhoP x)^3)⁻¹ * ⟪x,v⟫_ℝ) • x := by
  let r := rhoP x
  have hr : 0 < r := radialRho_pos x
  have hρ : HasFDerivAt (rhoP (V:=V)) (r⁻¹ • innerSL ℝ x) x := by
    have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (1:ℝ)).sqrt
      (by positivity : ‖x‖^2+1 ≠ 0))
    change HasFDerivAt rhoP ((1/(2*r)) • ((2:ℕ) • innerSL ℝ x)) x at h
    rw [two_nsmul,smul_add,←add_smul,show 1/(2*r)+1/(2*r)=r⁻¹ by field_simp; ring] at h
    exact h
  have hi := (hasFDerivAt_inv (𝕜:=ℝ) hr.ne').comp x hρ
  have h := hi.smul (hasFDerivAt_id x)
  have he := congrArg (fun T : V →L[ℝ] V => T v) h.fderiv
  change fderiv ℝ (cliffordRadialVector (V:=V)) x v = _ at he
  rw [he]
  simp only [add_apply,smul_apply,id_apply,smulRight_apply,comp_apply,toSpanSingleton_apply,
    innerSL_apply_apply,smul_eq_mul,sub_eq_add_neg]
  congr 1
  change (r⁻¹* ⟪x,v⟫_ℝ * -(r^2)⁻¹) • x = -(((r^3)⁻¹* ⟪x,v⟫_ℝ) • x)
  rw [← neg_smul]
  congr 1
  field_simp [hr.ne']

theorem norm_fderiv_cliffordRadialVector_apply_le (x v : V) :
    ‖fderiv ℝ (cliffordRadialVector (V:=V)) x v‖ ≤ 2*‖v‖ := by
  let r := rhoP x
  have hr : 0 < r := radialRho_pos x
  have h₁ : ‖r⁻¹ • v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ (radialRho_one_le x))
  have h₂ : ‖((r^3)⁻¹ * ⟪x,v⟫_ℝ) • x‖ ≤ ‖v‖ := by
    rw [norm_smul,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
    have hxy := norm_inner_le_norm (𝕜 := ℝ) x v
    have hsq : ‖x‖*‖x‖ ≤ r^2 := by
      rw [← pow_two]
      exact pow_le_pow_left₀ (norm_nonneg x) (radialRho_norm_le x) _
    calc
      _ ≤ ((r^3)⁻¹*(‖x‖*‖v‖))*‖x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy
          (inv_nonneg.mpr (pow_nonneg hr.le _))) (norm_nonneg x)
      _ = (r^3)⁻¹*(‖x‖*‖x‖)*‖v‖ := by ring
      _ ≤ (r^3)⁻¹*r^2*‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
          (inv_nonneg.mpr (pow_nonneg hr.le _))) (norm_nonneg v)
      _ = r⁻¹*‖v‖ := by field_simp [hr.ne']
      _ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ (radialRho_one_le x))
  rw [fderiv_cliffordRadialVector_apply]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

theorem norm_cliffordRadialVector_sq_ge (x : V) (hx : 1 ≤ ‖x‖) :
    1/2 ≤ ‖cliffordRadialVector x‖^2 := by
  rw [cliffordRadialVector,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (radialRho_pos x).le),
    mul_pow,inv_pow,rhoP,Real.sq_sqrt (by positivity)]
  have h : 0 < ‖x‖^2+1 := by positivity
  rw [inv_mul_eq_div,le_div_iff₀ h]
  nlinarith [sq_nonneg (‖x‖-1)]

end Bost.Lafforgue.Chart
