module

public import Bost.Lafforgue.Geometry.Mult
public import Bost.Lafforgue.Geometry.Radial

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob
open NormedSpace Set Filter Topology

namespace Bost.Lafforgue.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem polar_one {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : polar 1 A = 1 := by
  rw [polar, act_one hA, Matrix.mul_one, exp_neg_mul_exp]

theorem vec_zero_left {x : Matrix ι ι ℝ} (hx : xᵀ = x) : vec 0 x = x := by
  rw [vec, neg_zero, NormedSpace.exp_zero, act_one hx]

noncomputable def jq (u x : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ :=
  polar (exp u) (s • vec u x) * polar (exp (-u)) x

theorem jq_zero {x : Matrix ι ι ℝ} (hx : xᵀ = x) (s : ℝ) : jq 0 x s = 1 := by
  rw [jq, vec_zero_left hx, neg_zero, NormedSpace.exp_zero, polar_one (smul_symm hx s),
    polar_one hx, Matrix.mul_one]

theorem orth_mul_left {A B : Matrix ι ι ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
    (A * B)ᵀ * (A * B) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA, Matrix.one_mul, hB]

theorem orth_mul_right {A B : Matrix ι ι ℝ} (hA : A * Aᵀ = 1) (hB : B * Bᵀ = 1) :
    (A * B) * (A * B)ᵀ = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB, Matrix.one_mul, hA]

theorem jq_orth {u x : Matrix ι ι ℝ} (hx : xᵀ = x) (s : ℝ) :
    (jq u x s)ᵀ * jq u x s = 1 ∧ jq u x s * (jq u x s)ᵀ = 1 :=
  ⟨orth_mul_left (polar_transpose_mul (isUnit_exp u) (smul_symm (vec_transpose u x) s))
      (polar_transpose_mul (isUnit_exp (-u)) hx),
    orth_mul_right (polar_mul_transpose (isUnit_exp u) (smul_symm (vec_transpose u x) s))
      (polar_mul_transpose (isUnit_exp (-u)) hx)⟩

theorem polar_exp_neg {u x : Matrix ι ι ℝ} (hu : uᵀ = u) (hx : xᵀ = x) :
    polar (exp (-u)) x = (polar (exp u) (vec u x))ᵀ := by
  set P := polar (exp u) (vec u x) with hP
  have hP1 : Pᵀ * P = 1 := polar_transpose_mul (isUnit_exp u) (vec_transpose u x)
  have hprod : P * polar (exp (-u)) x = 1 := by
    have e : act (exp u) (vec u x) = x := act_exp_inv hu hx
    rw [hP, polar, polar, e, act_exp_neg_eq_vec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (exp (vec u x)), exp_mul_exp_neg, Matrix.one_mul,
      ← Matrix.mul_assoc (exp u), exp_mul_exp_neg, Matrix.one_mul, exp_neg_mul_exp]
  calc polar (exp (-u)) x = (Pᵀ * P) * polar (exp (-u)) x := by rw [hP1, Matrix.one_mul]
    _ = Pᵀ * (P * polar (exp (-u)) x) := Matrix.mul_assoc _ _ _
    _ = Pᵀ := by rw [hprod, Matrix.mul_one]

theorem vec_eq_conj {u x : Matrix ι ι ℝ} (hu : uᵀ = u) (hx : xᵀ = x) :
    vec u x = polar (exp (-u)) x * (-vec x u) * (polar (exp (-u)) x)ᵀ := by
  have h := vec_act (isUnit_exp (-u)) hx hu
  rw [act_exp_neg_self hu, act_exp_neg_eq_vec] at h
  have e : vec (vec u x) 0 = -vec u x := act_exp_zero (neg_symm (vec_transpose u x))
  rw [e] at h
  rw [Matrix.mul_neg, Matrix.neg_mul, ← h, neg_neg]

theorem frameL_deriv_geod_right {u x W : Matrix ι ι ℝ} (hu : uᵀ = u) (hx : xᵀ = x)
    (hW : Wᵀ = W) (s : ℝ) {O : Matrix ι ι ℝ} {a : ι → ℝ} (h1 : Oᵀ * O = 1) (h2 : O * Oᵀ = 1)
    (ha : -vec x u = O * Matrix.diagonal a * Oᵀ) :
    frameL (geod u s x) (deriv (fun t : ℝ => geod u s (x + t • W)) 0) =
      jq u x s * mult O (fun k l => hmul s (a k - a l)) (frameL x W) * (jq u x s)ᵀ := by
  set P1 := polar (exp (-u)) x with hP1
  have hP1a : P1ᵀ * P1 = 1 := polar_transpose_mul (isUnit_exp (-u)) hx
  have hP1b : P1 * P1ᵀ = 1 := polar_mul_transpose (isUnit_exp (-u)) hx
  have hY : HasDerivAt (fun t : ℝ => x + t • W) W 0 := hasDerivAt_line x W
  have hYs : ∀ t : ℝ, (x + t • W)ᵀ = x + t • W := fun t => by
    rw [Matrix.transpose_add, hx, smul_symm hW]
  have hf1 : frameL (vec u x) (deriv (fun t : ℝ => vec u (x + t • W)) 0) = P1 * frameL x W * P1ᵀ := by
    have h := frameL_act (isUnit_exp (-u)) hY hYs
    simp only [zero_smul, add_zero] at h
    exact h
  have hZ : HasDerivAt (fun t : ℝ => vec u (x + t • W)) (deriv (fun t : ℝ => vec u (x + t • W)) 0) 0 :=
    (differentiableAt_act (isUnit_exp (-u)) hY hYs).hasDerivAt
  have hf2 : frameL (geod u s x) (deriv (fun t : ℝ => geod u s (x + t • W)) 0) =
      polar (exp u) (s • vec u x) *
        frameL (s • vec u x) (s • deriv (fun t : ℝ => vec u (x + t • W)) 0) *
          (polar (exp u) (s • vec u x))ᵀ := by
    have h := frameL_act (isUnit_exp u) (hZ.const_smul s)
      (fun t => smul_symm (vec_transpose u (x + t • W)) s)
    simp only [Pi.smul_apply, zero_smul, add_zero] at h
    exact h
  have hx' : vec u x = (P1 * O) * Matrix.diagonal a * (P1 * O)ᵀ := by
    rw [vec_eq_conj hu hx, ← hP1, ha, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hO1 : (P1 * O)ᵀ * (P1 * O) = 1 := orth_mul_left hP1a h1
  have hO2 : (P1 * O) * (P1 * O)ᵀ = 1 := orth_mul_right hP1b h2
  have hO : P1ᵀ * (P1 * O) = O := by rw [← Matrix.mul_assoc, hP1a, Matrix.one_mul]
  rw [hf2, frameL_smul_smul hO1 hO2 hx' s, hf1, mult_conj hP1b, hO, jq, ← hP1,
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem norm_vec_sub_le {B u v : Matrix ι ι ℝ} (hu : uᵀ = u) (hv : vᵀ = v) :
    ‖vec B u - vec B v‖ ≤ pdist v u := by
  have h := norm_sub_le_pdist (vec_transpose B v) (vec_transpose B u)
  have e : pdist (vec B v) (vec B u) = pdist v u := pdist_act (isUnit_exp (-B)) hv hu
  rwa [e] at h

theorem norm_deriv_polar_radial_le {u x : Matrix ι ι ℝ} (hu : uᵀ = u) (_hx : xᵀ = x) {t : ℝ}
    (ht : 0 < t) (hB : geod u t x ≠ 0) :
    ‖deriv (fun s : ℝ => polar (exp u) (s • vec u x)) t‖ ≤
      2 * pdist u x * ‖u‖ / ‖geod u t x‖ := by
  set x' := vec u x with hx'def
  have hx' : x'ᵀ = x' := vec_transpose u x
  have h := norm_deriv_polar_le' (isUnit_exp u) (hasDerivAt_smul_const x' t)
    (fun s => smul_symm hx' s) (pdist u x / ‖geod u t x‖)
  have hT : exp (-(t • x')) * dexp (t • x') x' - dexp (t • x') x' * exp (-(t • x')) = 0 := by
    have hc : Commute (t • x') x' := (Commute.refl x').smul_left t
    rw [dexp_of_commute hc, ← Matrix.mul_assoc, exp_neg_mul_exp, Matrix.one_mul, Matrix.mul_assoc,
      ← (hc.neg_left.exp_left).eq, ← Matrix.mul_assoc, exp_mul_exp_neg, Matrix.one_mul, sub_self]
  rw [hT, norm_zero, mul_zero, zero_add] at h
  have hF : frameL (act (exp u) (t • x')) (deriv (fun s : ℝ => act (exp u) (s • x')) t) =
      polar (exp u) (t • x') * x' * (polar (exp u) (t • x'))ᵀ := frameL_geod x t
  have hBeq : act (exp u) (t • x') = geod u t x := rfl
  rw [hF, hBeq] at h
  refine h.trans ?_
  set P := polar (exp u) (t • x') with hP
  set B := geod u t x with hBdef
  have hBpos : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have hd : pdist u x = ‖x'‖ := pdist_eq_norm_vec hu x
  have hV : ‖P * x' * Pᵀ‖ = ‖x'‖ :=
    frob_norm_conj_orth (polar_transpose_mul (isUnit_exp u) (smul_symm hx' t))
  have ha : vec B u = -(t • (P * x' * Pᵀ)) := by
    have h0 := vec_act (isUnit_exp u) (smul_symm hx' t) Matrix.transpose_zero
    rw [act_exp_zero hu] at h0
    have e : vec (t • x') 0 = -(t • x') := act_exp_zero (neg_symm (smul_symm hx' t))
    rw [e, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul] at h0
    exact h0
  have hb : vec B 0 = -B := act_exp_zero (neg_symm (geod_transpose u t x))
  have hab : ‖vec B u - vec B 0‖ ≤ ‖u‖ := by
    have := norm_vec_sub_le (B := B) hu Matrix.transpose_zero
    rwa [pdist_zero_left hu] at this
  rcases (norm_nonneg x').eq_or_lt with h0 | hdpos
  · have hx0 : x' = 0 := norm_eq_zero.mp h0.symm
    rw [hd, ← h0, hx0, Matrix.mul_zero, Matrix.zero_mul, zero_div, zero_smul, sub_zero, norm_zero]
    simp
  · set d := ‖x'‖ with hddef
    have hna : ‖vec B u‖ = t * d := by
      rw [ha, norm_neg, norm_smul, hV, Real.norm_eq_abs, abs_of_pos ht]
    have hnb : ‖vec B 0‖ = ‖B‖ := by rw [hb, norm_neg]
    have hb0 : vec B 0 ≠ 0 := by rw [hb, neg_ne_zero]; exact hB
    have ht0 : t ≠ 0 := ht.ne'
    have hd0 : d ≠ 0 := hdpos.ne'
    have key : P * x' * Pᵀ - (pdist u x / ‖B‖) • B =
        d • (‖vec B 0‖⁻¹ • vec B 0 - ‖vec B u‖⁻¹ • vec B u) := by
      rw [hna, hnb, hb, ha, hd]
      simp only [smul_sub, smul_neg, smul_smul]
      rw [show d * ((t * d)⁻¹ * t) = 1 by field_simp, one_smul, div_eq_mul_inv]
      abel
    have hn := norm_normalize_sub_le (vec B u) (vec B 0) hb0
    have hn' : ‖‖vec B u‖⁻¹ • vec B u - ‖vec B 0‖⁻¹ • vec B 0‖ ≤ 2 * ‖u‖ / ‖B‖ := by
      refine hn.trans ?_
      rw [hnb]
      exact div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)
    rw [key, norm_smul, Real.norm_eq_abs, abs_of_pos hdpos, norm_sub_rev]
    calc d * ‖‖vec B u‖⁻¹ • vec B u - ‖vec B 0‖⁻¹ • vec B 0‖ ≤ d * (2 * ‖u‖ / ‖B‖) :=
          mul_le_mul_of_nonneg_left hn' hdpos.le
      _ = 2 * pdist u x * ‖u‖ / ‖B‖ := by rw [hd]; ring

theorem norm_polar_radial_sub_le {u x : Matrix ι ι ℝ} (hu : uᵀ = u) (hx : xᵀ = x) {s D : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hD : 0 < D) (hB : ∀ t ∈ Icc s 1, D ≤ ‖geod u t x‖) :
    ‖polar (exp u) (vec u x) - polar (exp u) (s • vec u x)‖ ≤
      2 * pdist u x * ‖u‖ / D * (1 - s) := by
  have hx' := vec_transpose u x
  have hd : ∀ t ∈ Icc s 1, HasDerivWithinAt (fun z : ℝ => polar (exp u) (z • vec u x))
      (deriv (fun z : ℝ => polar (exp u) (z • vec u x)) t) (Icc s 1) t := fun t _ =>
    ((hasDerivAt_polar (isUnit_exp u) (hasDerivAt_smul_const (vec u x) t)
      (fun z => smul_symm hx' z)).differentiableAt.hasDerivAt).hasDerivWithinAt
  have hb : ∀ t ∈ Ico s 1, ‖deriv (fun z : ℝ => polar (exp u) (z • vec u x)) t‖ ≤
      2 * pdist u x * ‖u‖ / D := fun t ht => by
    have hBt := hB t (Ico_subset_Icc_self ht)
    have hBpos : 0 < ‖geod u t x‖ := lt_of_lt_of_le hD hBt
    refine (norm_deriv_polar_radial_le hu hx (lt_of_lt_of_le hs0 ht.1)
      (norm_pos_iff.mp hBpos)).trans ?_
    exact div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg zero_le_two (pdist_nonneg _ _)) (norm_nonneg _)) hD hBt
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 (right_mem_Icc.mpr hs1)
  simp only [one_smul] at this
  exact this

theorem norm_jq_sub_one {u x : Matrix ι ι ℝ} (hu : uᵀ = u) (hx : xᵀ = x) (s : ℝ) :
    ‖jq u x s - 1‖ = ‖polar (exp u) (s • vec u x) - polar (exp u) (vec u x)‖ := by
  set P := polar (exp u) (vec u x) with hP
  have hP1 : Pᵀ * P = 1 := polar_transpose_mul (isUnit_exp u) (vec_transpose u x)
  have hP2 : P * Pᵀ = 1 := polar_mul_transpose (isUnit_exp u) (vec_transpose u x)
  rw [jq, polar_exp_neg hu hx, ← hP, ← hP2, ← Matrix.sub_mul,
    frob_norm_mul_orth_right (by rw [Matrix.transpose_transpose]; exact hP1)]

theorem jacobi_bound {u x W : Matrix ι ι ℝ} (hu : uᵀ = u) (hx : xᵀ = x) (hW : Wᵀ = W)
    {r R ρ : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (hρ : ‖u‖ ≤ ρ) (hN : R + ρ < ‖x‖) :
    ‖frameL (geod u (1 - r / pdist u x) x)
          (deriv (fun t : ℝ => geod u (1 - r / pdist u x) (x + t • W)) 0) -
        frameL (geod 0 (1 - r / ‖x‖) x) (deriv (fun t : ℝ => geod 0 (1 - r / ‖x‖) (x + t • W)) 0)‖ ≤
      (2 * R + 4 * R * ρ * ((Fintype.card ι : ℝ) ^ 2 + 1)) / (‖x‖ - R - ρ) * ‖frameL x W‖ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg u).trans hρ
  have hR0 : 0 ≤ R := hr0.trans hrR
  set D := ‖x‖ - R - ρ with hDdef
  have hDpos : 0 < D := by linarith
  have hxD : D ≤ ‖x‖ := by linarith
  have hxpos : 0 < ‖x‖ := by linarith
  set d := pdist u x with hddef
  have hdx : ‖x‖ - ‖u‖ ≤ d := (norm_sub_norm_le x u).trans (norm_sub_le_pdist hu hx)
  have hdD : D ≤ d := by linarith
  have hdpos : 0 < d := by linarith
  have hrd : r < d := by linarith
  have hrx : r < ‖x‖ := by linarith
  set s := 1 - r / d with hsdef
  set s0 := 1 - r / ‖x‖ with hs0def
  have hs0 : 0 < s := by
    have : r / d < 1 := (div_lt_one hdpos).mpr hrd
    linarith
  have hs1 : s ≤ 1 := by
    have : 0 ≤ r / d := div_nonneg hr0 hdpos.le
    linarith
  have hs0' : 0 < s0 := by
    have : r / ‖x‖ < 1 := (div_lt_one hxpos).mpr hrx
    linarith
  have hs1' : s0 ≤ 1 := by
    have : 0 ≤ r / ‖x‖ := div_nonneg hr0 hxpos.le
    linarith
  have h1s : 1 - s = r / d := by rw [hsdef]; ring
  have h1s0 : 1 - s0 = r / ‖x‖ := by rw [hs0def]; ring
  obtain ⟨O, a, h1, h2, ha, -⟩ := eq_orthogonal_diag (neg_symm (vec_transpose x u))
  obtain ⟨O0, b, h1', h2', hb, -⟩ := eq_orthogonal_diag (neg_symm (vec_transpose x 0))
  rw [frameL_deriv_geod_right hu hx hW s h1 h2 ha,
    frameL_deriv_geod_right Matrix.transpose_zero hx hW s0 h1' h2' hb, jq_zero hx]
  set F := frameL x W with hF
  set M1 := mult O (fun k l => hmul s (a k - a l)) F with hM1
  set M0 := mult O0 (fun k l => hmul s0 (b k - b l)) F with hM0
  set Q := jq u x s with hQ
  obtain ⟨hQ1, hQ2⟩ := jq_orth (u := u) hx s
  have hmain := norm_conj_sub_conj_le (P := Q) (Q := 1) (X := M1) (Y := M0) hQ1 hQ2
    (by rw [Matrix.transpose_one, Matrix.one_mul])
  have hM0n : ‖M0‖ ≤ ‖F‖ :=
    (norm_mult_le h1' h2' zero_le_one (fun k l => abs_hmul_le hs0'.le hs1' _) F).trans
      (le_of_eq (one_mul _))
  have hQn : ‖Q - 1‖ ≤ 2 * d * ‖u‖ / D * (1 - s) := by
    rw [hQ, norm_jq_sub_one hu hx, norm_sub_rev]
    refine norm_polar_radial_sub_le hu hx hs0 hs1 hDpos (fun t ht => ?_)
    have e := pdist_geod (x := x) hu t 1
    rw [geod_at_one hu hx] at e
    have h3 := norm_sub_le_pdist (geod_transpose u t x) hx
    have h4 := norm_sub_norm_le x (geod u t x)
    have h5 : |t - 1| * d ≤ r := by
      rw [abs_of_nonpos (by linarith [ht.2]), neg_sub]
      have : 1 - t ≤ r / d := by linarith [ht.1]
      calc (1 - t) * d ≤ r / d * d := mul_le_mul_of_nonneg_right this hdpos.le
        _ = r := div_mul_cancel₀ r hdpos.ne'
    linarith
  have hf : ∀ y z : ℝ, |Real.exp (-(r * |y|)) - Real.exp (-(r * |z|))| ≤ r * |y - z| :=
    fun y z => exp_neg_abs_lip hr0 y z
  have hm1 : ‖M1 - mult O (fun k l => Real.exp (-(r * |d⁻¹ * a k - d⁻¹ * a l|))) F‖ ≤
      r / d * ‖F‖ := by
    rw [hM1, mult_sub]
    refine norm_mult_le h1 h2 (div_nonneg hr0 hdpos.le) (fun k l => ?_) F
    have := hmul_close hs0.le hs1 (a k - a l)
    rw [h1s] at this
    have e : r * |d⁻¹ * a k - d⁻¹ * a l| = r / d * |a k - a l| := by
      rw [← mul_sub, abs_mul, abs_inv, abs_of_pos hdpos]
      ring
    rw [e]
    exact this
  have hm0 : ‖M0 - mult O0 (fun k l => Real.exp (-(r * |‖x‖⁻¹ * b k - ‖x‖⁻¹ * b l|))) F‖ ≤
      r / ‖x‖ * ‖F‖ := by
    rw [hM0, mult_sub]
    refine norm_mult_le h1' h2' (div_nonneg hr0 hxpos.le) (fun k l => ?_) F
    have := hmul_close hs0'.le hs1' (b k - b l)
    rw [h1s0] at this
    have e : r * |‖x‖⁻¹ * b k - ‖x‖⁻¹ * b l| = r / ‖x‖ * |b k - b l| := by
      rw [← mul_sub, abs_mul, abs_inv, abs_of_pos hxpos]
      ring
    rw [e]
    exact this
  have hlip := mult_lip (a := fun i => d⁻¹ * a i) (b := fun i => ‖x‖⁻¹ * b i) h1 h2 h1' h2' hr0
    (f := fun z => Real.exp (-(r * |z|))) hf F
  have hvu : ‖vec x u - vec x 0‖ ≤ ‖u‖ := by
    have := norm_vec_sub_le (B := x) hu Matrix.transpose_zero
    rwa [pdist_zero_left hu] at this
  have hx0v : vec x 0 = -x := act_exp_zero (neg_symm hx)
  have hx0 : ‖x‖ = ‖vec x 0‖ := by rw [hx0v, norm_neg]
  have hb0 : vec x 0 ≠ 0 := by
    rw [hx0v, neg_ne_zero]
    exact norm_pos_iff.mp hxpos
  have hd' : d = ‖vec x u‖ := by rw [hddef, pdist_comm hu hx, pdist_eq_norm_vec hx u]
  have hθ : ‖O * Matrix.diagonal (fun i => d⁻¹ * a i) * Oᵀ -
      O0 * Matrix.diagonal (fun i => ‖x‖⁻¹ * b i) * O0ᵀ‖ ≤ 2 * ‖u‖ / ‖x‖ := by
    rw [← smul_conj_diag, ← smul_conj_diag, ← ha, ← hb]
    calc ‖d⁻¹ • -vec x u - ‖x‖⁻¹ • -vec x 0‖ =
        ‖‖vec x u‖⁻¹ • vec x u - ‖vec x 0‖⁻¹ • vec x 0‖ := by
          rw [smul_neg, smul_neg, neg_sub_neg, norm_sub_rev, hd', hx0]
      _ ≤ 2 * ‖vec x u - vec x 0‖ / ‖vec x 0‖ := norm_normalize_sub_le _ _ hb0
      _ ≤ 2 * ‖u‖ / ‖x‖ := by
          rw [hx0]
          exact div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)
  set n := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hlip' : ‖mult O (fun k l => Real.exp (-(r * |d⁻¹ * a k - d⁻¹ * a l|))) F -
      mult O0 (fun k l => Real.exp (-(r * |‖x‖⁻¹ * b k - ‖x‖⁻¹ * b l|))) F‖ ≤
      2 * n ^ 2 * r * (2 * ‖u‖ / ‖x‖) * ‖F‖ := by
    refine hlip.trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ ?_) (norm_nonneg _)
    positivity
  have hM : ‖M1 - M0‖ ≤ (r / d + 2 * n ^ 2 * r * (2 * ‖u‖ / ‖x‖) + r / ‖x‖) * ‖F‖ := by
    set M1' := mult O (fun k l => Real.exp (-(r * |d⁻¹ * a k - d⁻¹ * a l|))) F
    set M0' := mult O0 (fun k l => Real.exp (-(r * |‖x‖⁻¹ * b k - ‖x‖⁻¹ * b l|))) F
    have e : M1 - M0 = (M1 - M1') + (M1' - M0') + (M0' - M0) := by abel
    rw [e]
    have hm0' : ‖M0' - M0‖ ≤ r / ‖x‖ * ‖F‖ := by rw [norm_sub_rev]; exact hm0
    calc ‖(M1 - M1') + (M1' - M0') + (M0' - M0)‖ ≤ ‖M1 - M1'‖ + ‖M1' - M0'‖ + ‖M0' - M0‖ :=
          norm_add₃_le
      _ ≤ r / d * ‖F‖ + 2 * n ^ 2 * r * (2 * ‖u‖ / ‖x‖) * ‖F‖ + r / ‖x‖ * ‖F‖ :=
          add_le_add (add_le_add hm1 hlip') hm0'
      _ = _ := by ring
  have hQ' : 2 * ‖Q - 1‖ * ‖M0‖ ≤ 2 * (2 * d * ‖u‖ / D * (1 - s)) * ‖F‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hQn zero_le_two) hM0n (norm_nonneg _)
      (by positivity)
  have t1 : r / d ≤ R / D := div_le_div₀ hR0 hrR hDpos hdD
  have t2 : r / ‖x‖ ≤ R / D := div_le_div₀ hR0 hrR hDpos hxD
  have hru : r * ‖u‖ ≤ R * ρ := mul_le_mul hrR hρ (norm_nonneg _) hR0
  have t3 : r * ‖u‖ / ‖x‖ ≤ R * ρ / D :=
    div_le_div₀ (mul_nonneg hR0 hρ0) hru hDpos hxD
  have t4 : r * ‖u‖ / D ≤ R * ρ / D := div_le_div_of_nonneg_right hru hDpos.le
  have e1 : 2 * (2 * d * ‖u‖ / D * (1 - s)) = 4 * (r * ‖u‖ / D) := by
    rw [h1s]
    field_simp
    ring
  have e2 : 2 * n ^ 2 * r * (2 * ‖u‖ / ‖x‖) = 4 * n ^ 2 * (r * ‖u‖ / ‖x‖) := by ring
  have eK : (2 * R + 4 * R * ρ * (n ^ 2 + 1)) / D =
      R / D + 4 * n ^ 2 * (R * ρ / D) + R / D + 4 * (R * ρ / D) := by ring
  have hcoef : r / d + 2 * n ^ 2 * r * (2 * ‖u‖ / ‖x‖) + r / ‖x‖ +
      2 * (2 * d * ‖u‖ / D * (1 - s)) ≤ (2 * R + 4 * R * ρ * (n ^ 2 + 1)) / D := by
    rw [e1, e2, eK]
    have := mul_le_mul_of_nonneg_left t3 (by positivity : (0 : ℝ) ≤ 4 * n ^ 2)
    linarith
  calc ‖Q * M1 * Qᵀ - 1 * M0 * 1ᵀ‖ ≤ ‖M1 - M0‖ + 2 * ‖Q - 1‖ * ‖M0‖ := hmain
    _ ≤ (r / d + 2 * n ^ 2 * r * (2 * ‖u‖ / ‖x‖) + r / ‖x‖) * ‖F‖ +
        2 * (2 * d * ‖u‖ / D * (1 - s)) * ‖F‖ := add_le_add hM hQ'
    _ = (r / d + 2 * n ^ 2 * r * (2 * ‖u‖ / ‖x‖) + r / ‖x‖ +
        2 * (2 * d * ‖u‖ / D * (1 - s))) * ‖F‖ := by ring
    _ ≤ (2 * R + 4 * R * ρ * (n ^ 2 + 1)) / D * ‖F‖ :=
        mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)

end Bost.Lafforgue.Geometry

namespace Bost.Lafforgue.SymGroup

open Bost.Lafforgue.Geometry

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : SymGroup ι}

theorem differentiable_geodV_x (u : S.V) (s : ℝ) : Differentiable ℝ fun y : S.V => S.geodV u s y := by
  have h0 : ContDiff ℝ 1 fun y : S.V => (u, s, y) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have h : ContDiff ℝ 1 ((fun p : S.V × ℝ × S.V => S.geodV p.1 p.2.1 p.2.2) ∘
      fun y : S.V => (u, s, y)) := contDiff_geodV.comp h0
  exact h.differentiable one_ne_zero

theorem valL_fderiv_geodV (u : S.V) (s : ℝ) (x w : S.V) :
    S.valL (fderiv ℝ (fun y : S.V => S.geodV u s y) x w) =
      deriv (fun t : ℝ => geod (S.valL u) s (S.valL x + t • S.valL w)) 0 := by
  have hD : HasFDerivAt (fun y : S.V => S.geodV u s y) (fderiv ℝ (fun y : S.V => S.geodV u s y) x)
      (x + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact (differentiable_geodV_x u s x).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    have h := HasDerivAt.const_add x (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) w)
    simp only [id_eq, one_smul] at h
    exact h
  have h1 := S.valL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD.comp_hasDerivAt (0 : ℝ) hl)
  have e : (fun t : ℝ => S.valL (S.geodV u s (x + t • w))) =
      fun t => geod (S.valL u) s (S.valL x + t • S.valL w) := by
    funext t
    rw [valL_geodV, map_add, map_smul]
  have h1' : HasDerivAt (fun t : ℝ => geod (S.valL u) s (S.valL x + t • S.valL w))
      (S.valL (fderiv ℝ (fun y : S.V => S.geodV u s y) x w)) 0 := by
    rw [← e]
    exact h1
  exact h1'.deriv.symm

theorem jacobi_closeV (R ρ₀ ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℝ, ∀ x u : S.V, ∀ r : ℝ, N ≤ ‖x‖ → ‖u‖ ≤ ρ₀ → r ∈ Icc (0 : ℝ) R →
      ‖(S.frameV (S.geodV x (r / S.distV u x) u) : S.V →L[ℝ] S.V).comp
            ((fderiv ℝ (fun y => S.geodV u (1 - r / S.distV u x) y) x).comp
              ((S.frameV x).symm : S.V →L[ℝ] S.V)) -
          (S.frameV (S.geodV x (r / ‖x‖) 0) : S.V →L[ℝ] S.V).comp
            ((fderiv ℝ (fun y => S.geodV 0 (1 - r / ‖x‖) y) x).comp
              ((S.frameV x).symm : S.V →L[ℝ] S.V))‖ ≤ ε := by
  set ρ := |ρ₀| with hρdef
  set K := 2 * R + 4 * R * ρ * ((Fintype.card ι : ℝ) ^ 2 + 1) with hKdef
  refine ⟨R + ρ + 1 + |K| / ε, fun x u r hx hu hr => ?_⟩
  have hR : 0 ≤ R := hr.1.trans hr.2
  have hρ0 : 0 ≤ ρ := abs_nonneg ρ₀
  have hρ : ‖u‖ ≤ ρ := hu.trans (le_abs_self ρ₀)
  have hK : 0 ≤ K := by positivity
  have hKε : 0 ≤ K / ε := div_nonneg hK hε.le
  rw [abs_of_nonneg hK] at hx
  have hDpos : 0 < ‖x‖ - R - ρ := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  set w := (S.frameV x).symm v with hw
  have hv : S.valL v = frameL (S.valL x) (S.valL w) := by
    rw [← valL_frameV, hw, ContinuousLinearEquiv.apply_symm_apply]
  rw [← norm_valL, map_sub, valL_frameV, valL_frameV, valL_fderiv_geodV, valL_fderiv_geodV,
    valL_geodV, valL_geodV, map_zero, ← norm_valL v, hv]
  have hd : S.distV u x = pdist (S.valL u) (S.valL x) := rfl
  rw [hd, ← norm_valL x]
  have hux := valL_symm u
  have hxx := valL_symm x
  have g1 : geod (S.valL x) (r / pdist (S.valL u) (S.valL x)) (S.valL u) =
      geod (S.valL u) (1 - r / pdist (S.valL u) (S.valL x)) (S.valL x) := by
    rw [geod_symm hux hxx, sub_sub_cancel]
  have g0 : geod (S.valL x) (r / ‖S.valL x‖) 0 = geod 0 (1 - r / ‖S.valL x‖) (S.valL x) := by
    rw [geod_symm Matrix.transpose_zero hxx, sub_sub_cancel]
  rw [g1, g0]
  have hb := jacobi_bound (R := R) (ρ := ρ) hux hxx (valL_symm w) hr.1 hr.2 (by rwa [norm_valL])
    (by rw [norm_valL]; linarith)
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [norm_valL, div_le_iff₀ hDpos]
  have h1 : ε * (K / ε) = K := by field_simp
  nlinarith

end Bost.Lafforgue.SymGroup
