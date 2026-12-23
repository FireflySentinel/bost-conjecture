module

public import Bost.Lafforgue.Dirac.Transform

@[expose] public section

open scoped InnerProductSpace
open LinearPMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

theorem res_eq_cfc_pos : res hT = cfc (fun r : ℝ => max r 0) (res hT) := by
  conv_lhs => rw [← cfc_id' ℝ (res hT) (isSelfAdjoint_res hT)]
  refine cfc_congr fun r hr => ?_
  exact (max_eq_left (spectrum_nonneg_of_nonneg (res_nonneg hT) hr)).symm

noncomputable def winv (s : ℝ) : E →L[ℂ] E :=
  cfc (fun r : ℝ => (1 + s ^ 2 * max r 0)⁻¹) (res hT)

theorem winv_spec (s : ℝ) : (1 + s ^ 2 • res hT) * winv hT s = 1 := by
  have hR := isSelfAdjoint_res hT
  have hpos : ∀ r : ℝ, 1 + s ^ 2 * max r 0 ≠ 0 := fun r => by positivity
  have hc : Continuous fun r : ℝ => 1 + s ^ 2 * max r 0 := by fun_prop
  have h1 : cfc (fun r : ℝ => 1 + s ^ 2 * max r 0) (res hT) = 1 + s ^ 2 • res hT := by
    rw [cfc_add (a := res hT) (fun _ => (1 : ℝ)) (fun r => s ^ 2 * max r 0),
      cfc_const_one ℝ (res hT),
      cfc_const_mul (s ^ 2) (fun r => max r 0), ← res_eq_cfc_pos]
  have h2 : cfc (fun r : ℝ => (1 + s ^ 2 * max r 0) * (1 + s ^ 2 * max r 0)⁻¹) (res hT) = 1 := by
    rw [← cfc_const_one ℝ (res hT)]
    exact cfc_congr fun r _ => mul_inv_cancel₀ (hpos r)
  rw [cfc_mul (fun r : ℝ => 1 + s ^ 2 * max r 0) (fun r => (1 + s ^ 2 * max r 0)⁻¹) (res hT)
    hc.continuousOn (hc.inv₀ hpos).continuousOn, h1] at h2
  exact h2

theorem winv_apply (s : ℝ) (x : E) : winv hT s x + (s ^ 2 : ℝ) • res hT (winv hT s x) = x := by
  have h := congrArg (fun L : E →L[ℂ] E => L x) (winv_spec hT s)
  simpa [add_mul] using h

theorem commute_res_winv (s : ℝ) : Commute (res hT) (winv hT s) :=
  (Commute.refl (res hT)).cfc_real _ |>.symm

theorem isSelfAdjoint_winv (s : ℝ) : IsSelfAdjoint (winv hT s) := cfc_predicate _ _

noncomputable def rlam (s : ℝ) : E →L[ℂ] E := res hT * winv hT s

noncomputable def glam (s : ℝ) : E →L[ℂ] E := resT hT * winv hT s

theorem isSelfAdjoint_rlam (s : ℝ) : IsSelfAdjoint (rlam hT s) :=
  ((isSelfAdjoint_res hT).commute_iff (isSelfAdjoint_winv hT s)).1 (commute_res_winv hT s)

theorem isSelfAdjoint_glam (s : ℝ) : IsSelfAdjoint (glam hT s) :=
  ((isSelfAdjoint_resT hT).commute_iff (isSelfAdjoint_winv hT s)).1
    ((commute_res_resT hT).cfc_real _).symm

theorem rlam_mem (s : ℝ) (x : E) : rlam hT s x ∈ T.domain := res_mem hT _

theorem tot_rlam (s : ℝ) (x : E) : tot T (rlam hT s x) = glam hT s x := rfl

theorem glam_mem (s : ℝ) (x : E) : glam hT s x ∈ T.domain := resT_mem hT _

theorem rlam_add_tot_glam (s : ℝ) (x : E) :
    ((1 + s ^ 2 : ℝ) : ℂ) • rlam hT s x + tot T (glam hT s x) = x := by
  have h1 := res_add_resT hT (winv hT s x)
  have h2 := winv_apply hT s x
  change ((1 + s ^ 2 : ℝ) : ℂ) • res hT (winv hT s x) + tot T (resT hT (winv hT s x)) = x
  have e : tot T (resT hT (winv hT s x)) = winv hT s x - res hT (winv hT s x) := by
    rw [eq_sub_iff_add_eq, add_comm]; exact h1
  rw [e]
  conv_rhs => rw [← h2]
  rw [← Complex.coe_smul, show ((1 + s ^ 2 : ℝ) : ℂ) = 1 + ((s ^ 2 : ℝ) : ℂ) by push_cast; ring,
    add_smul, one_smul]
  abel

theorem re_inner_rlam (s : ℝ) (x : E) :
    RCLike.re ⟪x, rlam hT s x⟫_ℂ = (1 + s ^ 2) * ‖rlam hT s x‖ ^ 2 + ‖glam hT s x‖ ^ 2 := by
  have e := rlam_add_tot_glam hT s x
  have key : ⟪x, rlam hT s x⟫_ℂ = ((1 + s ^ 2 : ℝ) : ℂ) * ⟪rlam hT s x, rlam hT s x⟫_ℂ +
      ⟪glam hT s x, glam hT s x⟫_ℂ := by
    calc ⟪x, rlam hT s x⟫_ℂ =
          ⟪((1 + s ^ 2 : ℝ) : ℂ) • rlam hT s x + tot T (glam hT s x), rlam hT s x⟫_ℂ := by rw [e]
      _ = _ := by
          rw [inner_add_left, inner_smul_left, Complex.conj_ofReal,
            sa_inner hT (glam_mem hT s x) (rlam_mem hT s x), tot_rlam]
  rw [key, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.re_to_complex, Complex.add_re, Complex.re_ofReal_mul]
  norm_cast

theorem norm_rlam_apply_le (s : ℝ) (x : E) : ‖rlam hT s x‖ ≤ ‖x‖ / (1 + s ^ 2) := by
  have h := re_inner_rlam hT s x
  have h1 : RCLike.re ⟪x, rlam hT s x⟫_ℂ ≤ ‖x‖ * ‖rlam hT s x‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hc : 0 < 1 + s ^ 2 := by positivity
  rw [le_div_iff₀ hc]
  by_cases hz : ‖rlam hT s x‖ = 0
  · rw [hz, zero_mul]; exact norm_nonneg _
  · have hp : 0 < ‖rlam hT s x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    nlinarith [sq_nonneg ‖glam hT s x‖]

theorem norm_glam_apply_sq_le (s : ℝ) (x : E) : ‖glam hT s x‖ ^ 2 ≤ ‖x‖ ^ 2 / (1 + s ^ 2) := by
  have h := re_inner_rlam hT s x
  have h1 : RCLike.re ⟪x, rlam hT s x⟫_ℂ ≤ ‖x‖ * ‖rlam hT s x‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hc : 0 < 1 + s ^ 2 := by positivity
  rw [le_div_iff₀ hc]
  nlinarith [sq_nonneg (‖x‖ - 2 * (1 + s ^ 2) * ‖rlam hT s x‖), sq_nonneg s]

theorem norm_rlam_le (s : ℝ) : ‖rlam hT s‖ ≤ 1 / (1 + s ^ 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
    rw [one_div_mul_eq_div]; exact norm_rlam_apply_le hT s x

theorem norm_glam_le (s : ℝ) : ‖glam hT s‖ ≤ 1 / Real.sqrt (1 + s ^ 2) := by
  have hc : 0 < 1 + s ^ 2 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h := norm_glam_apply_sq_le hT s x
  have h2 : ‖x‖ ^ 2 / (1 + s ^ 2) = (1 / Real.sqrt (1 + s ^ 2) * ‖x‖) ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hc.le]; ring
  rw [h2] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

section Two

variable {T₁ T₂ : E →ₗ.[ℂ] E} (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂) {Y Z : E →L[ℂ] E}
  (hY : ∀ x ∈ T₁.domain, Y x ∈ T₂.domain)
  (hZ : ∀ x ∈ T₁.domain, tot T₂ (Y x) - Y (tot T₁ x) = Z x)

include hY hZ in
theorem glam_intertwine (s : ℝ) :
    glam h₂ s * Y - Y * glam h₁ s =
      ((1 + s ^ 2 : ℝ) : ℂ) • (rlam h₂ s * Z * rlam h₁ s) - glam h₂ s * Z * glam h₁ s := by
  ext x
  refine ext_inner_right ℂ fun y => ?_
  set c : ℂ := ((1 + s ^ 2 : ℝ) : ℂ)
  set u := rlam h₁ s x
  set v := rlam h₂ s y
  have hu := rlam_mem h₁ s x
  have hv := rlam_mem h₂ s y
  have hg1 := glam_mem h₁ s x
  have hg2 := glam_mem h₂ s y
  have ex : c • u + tot T₁ (glam h₁ s x) = x := rlam_add_tot_glam h₁ s x
  have ey : c • v + tot T₂ (glam h₂ s y) = y := rlam_add_tot_glam h₂ s y
  have hYg : Y (glam h₁ s x) ∈ T₂.domain := hY _ hg1
  have hZg : tot T₂ (Y (glam h₁ s x)) - Y (tot T₁ (glam h₁ s x)) = Z (glam h₁ s x) := hZ _ hg1
  have hZu : tot T₂ (Y u) - Y (tot T₁ u) = Z u := hZ _ hu
  have hYu : Y u ∈ T₂.domain := hY _ hu
  have tu : tot T₁ u = glam h₁ s x := tot_rlam h₁ s x
  have tv : tot T₂ v = glam h₂ s y := tot_rlam h₂ s y
  have hcc : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
  have L1 : ⟪(glam h₂ s * Y) x, y⟫_ℂ = c * ⟪Y u, glam h₂ s y⟫_ℂ +
      ⟪Y (glam h₁ s x), tot T₂ (glam h₂ s y)⟫_ℂ - ⟪Z (glam h₁ s x), glam h₂ s y⟫_ℂ := by
    rw [mul_apply_eq_comp, sa_inner' (isSelfAdjoint_glam h₂ s)]
    conv_lhs => rw [← ex]
    rw [_root_.map_add, _root_.map_smul, inner_add_left, inner_smul_left, hcc]
    have e1 : Y (tot T₁ (glam h₁ s x)) = tot T₂ (Y (glam h₁ s x)) - Z (glam h₁ s x) := by
      rw [← hZg]; abel
    rw [e1, inner_sub_left, sa_inner h₂ hYg hg2]
    ring
  have L2 : ⟪(Y * glam h₁ s) x, y⟫_ℂ = c * ⟪Y (glam h₁ s x), v⟫_ℂ +
      ⟪Y (glam h₁ s x), tot T₂ (glam h₂ s y)⟫_ℂ := by
    rw [mul_apply_eq_comp]
    conv_lhs => rw [← ey]
    rw [inner_add_right, inner_smul_right]
  have L3 : ⟪Y u, glam h₂ s y⟫_ℂ = ⟪Y (glam h₁ s x), v⟫_ℂ + ⟪Z u, v⟫_ℂ := by
    rw [← tv, ← sa_inner h₂ hYu hv]
    have e2 : tot T₂ (Y u) = Y (tot T₁ u) + Z u := by rw [← hZu]; abel
    rw [e2, tu, inner_add_left]
  have R1 : ⟪(c • (rlam h₂ s * Z * rlam h₁ s) - glam h₂ s * Z * glam h₁ s) x, y⟫_ℂ =
      c * ⟪Z u, v⟫_ℂ - ⟪Z (glam h₁ s x), glam h₂ s y⟫_ℂ := by
    rw [_root_.sub_apply, _root_.smul_apply, inner_sub_left,
      inner_smul_left, hcc, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, sa_inner' (isSelfAdjoint_rlam h₂ s),
      sa_inner' (isSelfAdjoint_glam h₂ s)]
  rw [_root_.sub_apply, inner_sub_left, L1, L2, L3, R1]
  ring

end Two

end Bost.Lafforgue.Dirac
