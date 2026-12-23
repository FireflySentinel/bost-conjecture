module

public import Bost.Lafforgue.Geometry.Polar
public import Bost.Lafforgue.Geometry.Space

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob
open NormedSpace Set Filter Topology

namespace Bost.Lafforgue.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem frameL_le_shc {C : Matrix ι ι ℝ} (hC : Cᵀ = C) (W : Matrix ι ι ℝ) :
    ‖frameL C W‖ ≤ shc (Real.sqrt 2 * ‖C‖) * ‖W‖ := by
  obtain ⟨O, a, h1, h2, hCO, -⟩ := eq_orthogonal_diag hC
  have hW : W = O * Matrix.of (fun k l => 1 * (Oᵀ * W * O) k l) * Oᵀ := by
    conv_lhs => rw [← conj_conj h2 W]
    congr 2
    ext k l
    rw [Matrix.of_apply, one_mul]
  rw [hCO, frameL_spectral h1 h2]
  conv_rhs => rw [hW]
  refine conj_norm_le_of_mult h1 (shc_pos _).le (fun k l => ?_) _
  rw [abs_one, mul_one, abs_of_pos (shc_pos _)]
  apply shc_le_shc
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))]
  exact abs_sub_le_sqrt_two_norm h1 a k l

theorem pdist_le_segment {a b : Matrix ι ι ℝ} (ha : aᵀ = a) (hb : bᵀ = b) {R : ℝ}
    (haR : ‖a‖ ≤ R) (hbR : ‖b‖ ≤ R) : pdist a b ≤ shc (Real.sqrt 2 * R) * ‖b - a‖ := by
  have hs : ∀ s : ℝ, (a + s • (b - a))ᵀ = a + s • (b - a) := fun s => by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub, ha, hb]
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => a + s • (b - a)) (b - a) s := fun s => by
    have h := ((hasDerivAt_id s).smul_const (b - a)).const_add a
    simp only [id_eq, one_smul] at h
    exact h
  have hR : 0 ≤ R := (norm_nonneg a).trans haR
  have h := pdist_le_of_speed (σ := fun s : ℝ => a + s • (b - a)) (σ' := fun _ => b - a)
    (K := shc (Real.sqrt 2 * R) * ‖b - a‖) hs hd (fun s hs' => by
      refine (frameL_le_shc (hs s) _).trans ?_
      refine mul_le_mul_of_nonneg_right (shc_le_shc ?_) (norm_nonneg _)
      have hn : ‖a + s • (b - a)‖ ≤ R := by
        rw [show a + s • (b - a) = (1 - s) • a + s • b by
          rw [smul_sub, sub_smul, one_smul]; abel]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs'.1,
          abs_of_nonneg (by linarith [hs'.2])]
        nlinarith [hs'.1, hs'.2]
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)),
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hR)]
      exact mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg 2))
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h
  exact h

theorem norm_normalize_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E)
    (hb : b ≠ 0) : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have hb' : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = (‖a‖⁻¹ - ‖b‖⁻¹) • a + ‖b‖⁻¹ • (a - b) := by
    rw [sub_smul, smul_sub]
    abel
  have h1 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • a‖ ≤ ‖a - b‖ / ‖b‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    by_cases ha : a = 0
    · rw [ha, norm_zero, mul_zero]
      positivity
    · have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have e2 : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖a‖ = |‖b‖ - ‖a‖| / ‖b‖ := by
        rw [show ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) by field_simp, abs_div,
          abs_of_pos (mul_pos ha' hb')]
        field_simp
      rw [e2]
      refine div_le_div_of_nonneg_right ?_ hb'.le
      rw [norm_sub_rev]
      exact abs_norm_sub_norm_le b a
  have h2 : ‖‖b‖⁻¹ • (a - b)‖ = ‖a - b‖ / ‖b‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [h2, mul_div_assoc]
  linarith

theorem norm_conj_sub_conj_le {P Q X Y : Matrix ι ι ℝ} (hP1 : Pᵀ * P = 1) (_hP2 : P * Pᵀ = 1)
    (hQ1 : Qᵀ * Q = 1) : ‖P * X * Pᵀ - Q * Y * Qᵀ‖ ≤ ‖X - Y‖ + 2 * ‖P - Q‖ * ‖Y‖ := by
  have e : P * X * Pᵀ - Q * Y * Qᵀ =
      P * (X - Y) * Pᵀ + (P - Q) * Y * Pᵀ + Q * Y * (P - Q)ᵀ := by
    rw [Matrix.transpose_sub]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [e]
  have n1 : ‖P * (X - Y) * Pᵀ‖ = ‖X - Y‖ := frob_norm_conj_orth hP1
  have n2 : ‖(P - Q) * Y * Pᵀ‖ ≤ ‖P - Q‖ * ‖Y‖ := by
    rw [frob_norm_mul_orth_right (O := Pᵀ) (by rw [Matrix.transpose_transpose]; exact hP1)]
    exact Matrix.frobenius_norm_mul _ _
  have n3 : ‖Q * Y * (P - Q)ᵀ‖ ≤ ‖P - Q‖ * ‖Y‖ := by
    rw [Matrix.mul_assoc, frob_norm_mul_orth_left hQ1]
    refine (Matrix.frobenius_norm_mul _ _).trans (le_of_eq ?_)
    rw [Matrix.frobenius_norm_transpose, mul_comm]
  have := norm_add_le (P * (X - Y) * Pᵀ + (P - Q) * Y * Pᵀ) (Q * Y * (P - Q)ᵀ)
  have := norm_add_le (P * (X - Y) * Pᵀ) ((P - Q) * Y * Pᵀ)
  linarith

theorem radial_bound {x u : Matrix ι ι ℝ} (hx : xᵀ = x) (hu : uᵀ = u) (hux : ‖u‖ < ‖x‖)
    {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    ‖(pdist u x)⁻¹ • frameL (geod x (r / pdist u x) u)
          (deriv (fun t => geod x t u) (r / pdist u x)) -
        ‖x‖⁻¹ • frameL (geod x (r / ‖x‖) 0) (deriv (fun t => geod x t 0) (r / ‖x‖))‖ ≤
      (1 + 4 * R * shc (Real.sqrt 2 * R)) * (2 * ‖u‖ / ‖x‖) := by
  rw [frameL_geod, frameL_geod]
  set a := vec x u with ha
  set b := vec x (0 : Matrix ι ι ℝ) with hb
  have hb0 : b = -x := act_exp_zero (neg_symm hx)
  have hnb : ‖b‖ = ‖x‖ := by rw [hb0, norm_neg]
  have hd : pdist u x = ‖a‖ := by rw [pdist_comm hu hx, pdist_eq_norm_vec hx u]
  have hab : ‖a - b‖ ≤ ‖u‖ := by
    have hg := isUnit_exp (-x)
    have h := norm_sub_le_pdist (act_transpose (exp (-x)) 0) (act_transpose (exp (-x)) u)
    rw [pdist_act hg Matrix.transpose_zero hu, pdist_zero_left hu] at h
    exact h
  have hxpos : 0 < ‖x‖ := lt_of_le_of_lt (norm_nonneg u) hux
  have hapos : 0 < ‖a‖ := by
    have := norm_sub_norm_le b a
    rw [norm_sub_rev] at this
    linarith
  have hbne : b ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnb
    linarith
  rw [hd, ← hnb]
  set ξa := ‖a‖⁻¹ • a with hξa
  set ξb := ‖b‖⁻¹ • b with hξb
  have hsa : aᵀ = a := vec_transpose x u
  have hsb : bᵀ = b := vec_transpose x 0
  have hξas : ξaᵀ = ξa := smul_symm hsa _
  have hξbs : ξbᵀ = ξb := smul_symm hsb _
  have hna : ‖ξa‖ = 1 := by
    rw [hξa, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hapos.ne']
  have hnb1 : ‖ξb‖ = 1 := by
    rw [hξb, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hbne).ne']
  have er : ∀ c : Matrix ι ι ℝ, (r / ‖c‖) • c = r • (‖c‖⁻¹ • c) := fun c => by
    rw [smul_smul, div_eq_mul_inv]
  have ec : ∀ (c : ℝ) (P X : Matrix ι ι ℝ), c • (P * X * Pᵀ) = P * (c • X) * Pᵀ := fun c P X => by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [er a, er b, ec, ec, ← hξa, ← hξb]
  set Pa := polar (exp x) (r • ξa)
  set Pb := polar (exp x) (r • ξb)
  have hgx := isUnit_exp x
  have hPa1 : Paᵀ * Pa = 1 := polar_transpose_mul hgx (smul_symm hξas r)
  have hPa2 : Pa * Paᵀ = 1 := polar_mul_transpose hgx (smul_symm hξas r)
  have hPb1 : Pbᵀ * Pb = 1 := polar_transpose_mul hgx (smul_symm hξbs r)
  have hmain := norm_conj_sub_conj_le (X := ξa) (Y := ξb) hPa1 hPa2 hPb1
  have hP : ‖Pa - Pb‖ ≤ 2 * (shc (Real.sqrt 2 * R) * (R * ‖ξa - ξb‖)) := by
    have h1 := norm_polar_sub_le hgx (smul_symm hξbs r) (smul_symm hξas r)
    have hrR' : ∀ ξ : Matrix ι ι ℝ, ‖ξ‖ = 1 → ‖r • ξ‖ ≤ R := fun ξ hξ => by
      rw [norm_smul, hξ, mul_one, Real.norm_eq_abs, abs_of_nonneg hr0]
      exact hrR
    have h2 := pdist_le_segment (smul_symm hξbs r) (smul_symm hξas r) (hrR' ξb hnb1) (hrR' ξa hna)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0] at h2
    have h3 : shc (Real.sqrt 2 * R) * (r * ‖ξa - ξb‖) ≤ shc (Real.sqrt 2 * R) * (R * ‖ξa - ξb‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrR (norm_nonneg _))
        (shc_pos _).le
    linarith
  have hξ : ‖ξa - ξb‖ ≤ 2 * ‖u‖ / ‖b‖ := by
    refine (norm_normalize_sub_le a b hbne).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)
  have hR : 0 ≤ R := hr0.trans hrR
  have hK : 0 ≤ 4 * R * shc (Real.sqrt 2 * R) := by
    have := (shc_pos (Real.sqrt 2 * R)).le
    positivity
  rw [hnb1, mul_one] at hmain
  calc _ ≤ ‖ξa - ξb‖ + 2 * ‖Pa - Pb‖ := hmain
    _ ≤ ‖ξa - ξb‖ + 2 * (2 * (shc (Real.sqrt 2 * R) * (R * ‖ξa - ξb‖))) := by linarith
    _ = (1 + 4 * R * shc (Real.sqrt 2 * R)) * ‖ξa - ξb‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hξ (by linarith)

end Bost.Lafforgue.Geometry

namespace Bost.Lafforgue.SymGroup

open Bost.Lafforgue.Geometry

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : SymGroup ι}

theorem valL_frameV_fderiv_smul (g : ↥S.G) (A v : S.V) :
    S.valL (S.frameV (g • A) (fderiv ℝ (fun B : S.V => g • B) A ((S.frameV A).symm v))) =
      polar ((g : GL ι ℝ) : Matrix ι ι ℝ) (S.valL A) * S.valL v *
        (polar ((g : GL ι ℝ) : Matrix ι ι ℝ) (S.valL A))ᵀ := by
  set w := (S.frameV A).symm v
  have hD : HasFDerivAt (fun B : S.V => g • B) (fderiv ℝ (fun B : S.V => g • B) A) A :=
    ((contDiff_smulV (n := 1) g).differentiable one_ne_zero A).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => A + s • w) w 0 := by
    have h := HasDerivAt.const_add A (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) w)
    simp only [id_eq, one_smul] at h
    exact h
  have hD' : HasFDerivAt (fun B : S.V => g • B) (fderiv ℝ (fun B : S.V => g • B) A)
      (A + (0 : ℝ) • w) := by rw [zero_smul, add_zero]; exact hD
  have h1 := S.valL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD'.comp_hasDerivAt (0 : ℝ) hl)
  have hY : HasDerivAt (fun s : ℝ => S.valL A + s • S.valL w) (S.valL w) 0 := by
    have h := HasDerivAt.const_add (S.valL A) (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ))
      (S.valL w))
    simp only [id_eq, one_smul] at h
    exact h
  have hs : ∀ s : ℝ, (S.valL A + s • S.valL w)ᵀ = S.valL A + s • S.valL w := fun s => by
    rw [Matrix.transpose_add, valL_symm, smul_symm (valL_symm w)]
  have h2 := (differentiableAt_act (isUnit_coe g) hY hs).hasDerivAt
  have e : (fun s : ℝ => S.valL (g • (A + s • w))) =
      fun s => act ((g : GL ι ℝ) : Matrix ι ι ℝ) (S.valL A + s • S.valL w) := by
    funext s
    rw [valL_smul, map_add, map_smul]
  have h1' : HasDerivAt (fun s : ℝ => act ((g : GL ι ℝ) : Matrix ι ι ℝ) (S.valL A + s • S.valL w))
      (S.valL (fderiv ℝ (fun B : S.V => g • B) A w)) 0 := by
    rw [← e]
    exact h1
  have hu := h1'.unique h2
  have hf := frameL_act (isUnit_coe g) hY hs
  simp only [zero_smul, add_zero] at hf
  rw [valL_frameV, valL_smul, hu]
  refine hf.trans ?_
  rw [← valL_frameV, ContinuousLinearEquiv.apply_symm_apply]

theorem frameV_fderiv_smul_lip :
    ∃ c : ℝ, ∀ (g : ↥S.G) (w : S.V), ‖w‖ ≤ 1 →
      ‖(S.frameV (g • w) : S.V →L[ℝ] S.V).comp ((fderiv ℝ (fun B : S.V => g • B) w).comp
          ((S.frameV w).symm : S.V →L[ℝ] S.V)) -
        (S.frameV (g • 0) : S.V →L[ℝ] S.V).comp (fderiv ℝ (fun B : S.V => g • B) 0)‖ ≤
        c * ‖w‖ := by
  refine ⟨4, fun g w _ => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
  have e0 : fderiv ℝ (fun B : S.V => g • B) 0 v =
      fderiv ℝ (fun B : S.V => g • B) 0 ((S.frameV 0).symm v) := by
    rw [frameV_zero]
    rfl
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, e0, ← norm_valL, map_sub, valL_frameV_fderiv_smul,
    valL_frameV_fderiv_smul, show S.valL (0 : S.V) = 0 from map_zero _]
  have hg := isUnit_coe g
  have h := norm_conj_sub_conj_le (X := S.valL v) (Y := S.valL v)
    (polar_transpose_mul hg (valL_symm w)) (polar_mul_transpose hg (valL_symm w))
    (polar_transpose_mul hg (valL_symm (0 : S.V)))
  rw [sub_self, norm_zero, zero_add] at h
  have hp := norm_polar_sub_le hg (valL_symm (0 : S.V)) (valL_symm w)
  rw [map_zero, pdist_zero_left (valL_symm w), norm_valL] at hp
  rw [map_zero] at h
  rw [norm_valL] at h
  have := mul_le_mul_of_nonneg_right hp (norm_nonneg v)
  linarith

theorem radial_closeV (R ρ₀ ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℝ, ∀ x u : S.V, ∀ r : ℝ, N ≤ ‖x‖ → ‖u‖ ≤ ρ₀ → r ∈ Icc (0 : ℝ) R →
      ‖(S.distV u x)⁻¹ • S.frameV (S.geodV x (r / S.distV u x) u)
            (fderiv ℝ (fun t : ℝ => S.geodV x t u) (r / S.distV u x) 1) -
          ‖x‖⁻¹ • S.frameV (S.geodV x (r / ‖x‖) 0)
            (fderiv ℝ (fun t : ℝ => S.geodV x t 0) (r / ‖x‖) 1)‖ ≤ ε := by
  set K := 1 + 4 * R * shc (Real.sqrt 2 * R)
  refine ⟨|ρ₀| + 1 + 2 * |ρ₀| * |K| / ε, fun x u r hx hu hr => ?_⟩
  have hR : 0 ≤ R := hr.1.trans hr.2
  have hK : 0 ≤ K := by
    have := (shc_pos (Real.sqrt 2 * R)).le
    positivity
  have hρ : ‖u‖ ≤ |ρ₀| := hu.trans (le_abs_self ρ₀)
  have hN : 0 ≤ 2 * |ρ₀| * |K| / ε := by positivity
  have hux : ‖S.valL u‖ < ‖S.valL x‖ := by
    rw [norm_valL, norm_valL]
    linarith
  have hb := radial_bound (valL_symm x) (valL_symm u) hux hr.1 hr.2
  rw [← norm_valL, map_sub, map_smul, map_smul, valL_frameV, valL_frameV, fderiv_apply_one_eq_deriv,
    fderiv_apply_one_eq_deriv, valL_deriv_geodV, valL_deriv_geodV, valL_geodV, valL_geodV, map_zero]
  have hn : ‖x‖ = ‖S.valL x‖ := (norm_valL x).symm
  have hd : S.distV u x = pdist (S.valL u) (S.valL x) := rfl
  rw [hd, hn]
  refine hb.trans ?_
  rw [norm_valL, norm_valL]
  change K * (2 * ‖u‖ / ‖x‖) ≤ ε
  have hxpos : 0 < ‖x‖ := by linarith [abs_nonneg ρ₀]
  rw [abs_of_nonneg hK] at hN hx
  have h1 : ε * (2 * |ρ₀| * K / ε) = 2 * |ρ₀| * K := by field_simp
  have h3 : 2 * |ρ₀| * K / ε ≤ ‖x‖ := by linarith [abs_nonneg ρ₀]
  have h2 : 2 * |ρ₀| * K ≤ ε * ‖x‖ := by
    have := mul_le_mul_of_nonneg_left h3 hε.le
    linarith
  rw [show K * (2 * ‖u‖ / ‖x‖) = 2 * K * ‖u‖ / ‖x‖ by ring, div_le_iff₀ hxpos]
  nlinarith

end Bost.Lafforgue.SymGroup
