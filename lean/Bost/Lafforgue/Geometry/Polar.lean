module

public import Bost.Lafforgue.Geometry.Geod

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob
open NormedSpace Set Filter Topology

namespace Bost.Lafforgue.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem two_smul_dexp_two_smul (A W : Matrix ι ι ℝ) :
    (2 : ℝ) • dexp ((2 : ℝ) • A) W = dexp A W * exp A + exp A * dexp A W := by
  have hY : HasDerivAt (fun s : ℝ => (2 : ℝ) • (A + s • W)) ((2 : ℝ) • W) 0 :=
    (hasDerivAt_line A W).const_smul (2 : ℝ)
  have hE := hasDerivAt_exp_line A W
  have hΓ : HasDerivAt (fun s : ℝ => exp (A + s • W) * exp (A + s • W))
      (dexp A W * exp A + exp A * dexp A W) 0 := by
    have h := hE.mul hE
    simp only [zero_smul, add_zero] at h
    exact h
  have := dexp_deriv_of_exp_eq hY hΓ (fun s => exp_two_smul _)
  simp only [zero_smul, add_zero, map_smul] at this
  exact this

theorem two_smul_frameL (A W : Matrix ι ι ℝ) :
    (2 : ℝ) • frameL A W = exp (-A) * dexp A W + dexp A W * exp (-A) := by
  rw [frameL_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, two_smul_dexp_two_smul, Matrix.mul_add,
    Matrix.add_mul]
  simp only [Matrix.mul_assoc, exp_mul_exp_neg, Matrix.mul_one]
  rw [← Matrix.mul_assoc (exp (-A)) (exp A), exp_neg_mul_exp, Matrix.one_mul]

theorem conj_mul_conj' {O : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) (X Y : Matrix ι ι ℝ) :
    (O * X * Oᵀ) * (O * Y * Oᵀ) = O * (X * Y) * Oᵀ := by
  have hc : ∀ M : Matrix ι ι ℝ, Oᵀ * (O * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hc]

theorem norm_skew_le {C W : Matrix ι ι ℝ} (hC : Cᵀ = C) (c : ℝ) :
    ‖exp (-C) * dexp C W - dexp C W * exp (-C)‖ ≤
      ‖exp (-C) * dexp C W + dexp C W * exp (-C) - c • C‖ := by
  obtain ⟨O, μ, h1, h2, hCO, -⟩ := eq_orthogonal_diag hC
  rw [hCO, neg_conj_diag, exp_conj_diag h1 h2, dexp_spectral h1 h2, conj_mul_conj' h1,
    conj_mul_conj' h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.add_mul, ← Matrix.mul_add,
    smul_conj_diag, ← Matrix.sub_mul, ← Matrix.mul_sub, frob_norm_conj_orth h1,
    frob_norm_conj_orth h1]
  refine (frob_norm_le_of_entry zero_le_one fun k l => ?_).trans (le_of_eq (one_mul _))
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply, one_mul]
  by_cases hkl : k = l
  · subst hkl
    have e : ∀ a X : ℝ, a * X - X * a = 0 := fun a X => by ring
    rw [e, abs_zero]
    exact abs_nonneg _
  · rw [ite_eq_right hkl, sub_zero]
    have e : ∀ a b X : ℝ, 0 < a → 0 < b → |a * X - X * b| ≤ |a * X + X * b| := fun a b X ha hb => by
      rw [show a * X - X * b = (a - b) * X by ring, show a * X + X * b = (a + b) * X by ring,
        abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_pos (by linarith : 0 < a + b), abs_le]
      constructor <;> linarith
    exact e _ _ _ (Real.exp_pos _) (Real.exp_pos _)

theorem frameL_neg {B : Matrix ι ι ℝ} (hB : Bᵀ = B) (W : Matrix ι ι ℝ) :
    frameL (-B) W = frameL B W := by
  obtain ⟨O, μ, h1, h2, hBO, -⟩ := eq_orthogonal_diag hB
  rw [hBO, neg_conj_diag, frameL_spectral h1 h2, frameL_spectral h1 h2]
  congr 2
  ext k l
  rw [Matrix.of_apply, Matrix.of_apply, show -μ k - -μ l = -(μ k - μ l) by ring, shc_neg]

omit [DecidableEq ι] in
theorem deriv_symm_of_symm {Y : ℝ → Matrix ι ι ℝ} {Y' : Matrix ι ι ℝ} {t : ℝ}
    (hY : HasDerivAt Y Y' t) (hs : ∀ s, (Y s)ᵀ = Y s) : Y'ᵀ = Y' := by
  have h1 : HasDerivAt (fun s => transposeCLM (Y s)) (transposeCLM Y') t :=
    transposeCLM.hasFDerivAt.comp_hasDerivAt t hY
  have e : (fun s => transposeCLM (Y s)) = Y := funext fun s => by rw [transposeCLM_apply, hs]
  rw [e] at h1
  rw [← transposeCLM_apply]
  exact h1.unique hY

theorem hasDerivAt_polar {g : Matrix ι ι ℝ} (hg : IsUnit g) {Y : ℝ → Matrix ι ι ℝ}
    {Y' : Matrix ι ι ℝ} {t : ℝ} (hY : HasDerivAt Y Y' t) (hs : ∀ s, (Y s)ᵀ = Y s) :
    HasDerivAt (fun s => polar g (Y s))
      (dexp (-act g (Y t)) (-deriv (fun s => act g (Y s)) t) * g * exp (Y t) +
        exp (-act g (Y t)) * g * dexp (Y t) Y') t := by
  have hB := (differentiableAt_act hg hY hs).hasDerivAt
  have h1 : HasDerivAt (fun s => exp (-act g (Y s)))
      (dexp (-act g (Y t)) (-deriv (fun s => act g (Y s)) t)) t :=
    HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_exp _) hB.neg
  have h2 : HasDerivAt (fun s => exp (Y s)) (dexp (Y t) Y') t :=
    HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_exp _) hY
  exact (h1.mul_const g).mul h2

theorem norm_deriv_polar_le' {g : Matrix ι ι ℝ} (hg : IsUnit g) {Y : ℝ → Matrix ι ι ℝ}
    {Y' : Matrix ι ι ℝ} {t : ℝ} (hY : HasDerivAt Y Y' t) (hs : ∀ s, (Y s)ᵀ = Y s) (c : ℝ) :
    ‖deriv (fun s => polar g (Y s)) t‖ ≤
      1 / 2 * ‖exp (-Y t) * dexp (Y t) Y' - dexp (Y t) Y' * exp (-Y t)‖ +
        ‖frameL (act g (Y t)) (deriv (fun s => act g (Y s)) t) - c • act g (Y t)‖ := by
  have hP := hasDerivAt_polar hg hY hs
  have hd : deriv (fun s => polar g (Y s)) t =
      dexp (-act g (Y t)) (-deriv (fun s => act g (Y s)) t) * g * exp (Y t) +
        exp (-act g (Y t)) * g * dexp (Y t) Y' := hP.deriv
  rw [hd]
  set A := Y t with hA
  set B := act g A with hBdef
  set B' := deriv (fun s => act g (Y s)) t with hB'
  set P := polar g A with hPdef
  set P' := dexp (-B) (-B') * g * exp A + exp (-B) * g * dexp A Y' with hP'
  have hAs : Aᵀ = A := hs t
  have hBs : Bᵀ = B := act_transpose g A
  have hY's : Y'ᵀ = Y' := deriv_symm_of_symm hY hs
  have hBd := (differentiableAt_act hg hY hs).hasDerivAt
  have hB's : B'ᵀ = B' := deriv_symm_of_symm hBd (fun s => act_transpose g (Y s))
  have hPP : P * Pᵀ = 1 := polar_mul_transpose hg hAs
  have hPP' : Pᵀ * P = 1 := polar_transpose_mul hg hAs
  have hge : g * exp A = exp B * P := by
    rw [hPdef, polar, ← hBdef]
    simp only [← Matrix.mul_assoc]
    rw [exp_mul_exp_neg, Matrix.one_mul]
  have heg : exp (-B) * g = P * exp (-A) := by
    rw [hPdef, polar, ← hBdef, Matrix.mul_assoc _ (exp A), exp_mul_exp_neg, Matrix.mul_one]
  set T := exp (-A) * dexp A Y' with hT
  set S := dexp (-B) B' * exp B with hS
  have hΩ : Pᵀ * P' = T - Pᵀ * S * P := by
    rw [hP', Matrix.mul_assoc (dexp (-B) (-B')), hge, heg, map_neg, Matrix.mul_add]
    simp only [← Matrix.mul_assoc]
    rw [hPP', Matrix.one_mul, hT, hS]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hskew : (Pᵀ * P')ᵀ = -(Pᵀ * P') := by
    have h1 : HasDerivAt (fun s => transposeCLM (polar g (Y s)) * polar g (Y s))
        (transposeCLM P' * P + transposeCLM P * P') t :=
      (transposeCLM.hasFDerivAt.comp_hasDerivAt t hP).mul hP
    have e : (fun s => transposeCLM (polar g (Y s)) * polar g (Y s)) = fun _ => 1 :=
      funext fun s => by rw [transposeCLM_apply, polar_transpose_mul hg (hs s)]
    rw [e] at h1
    have h0 := h1.unique (hasDerivAt_const t (1 : Matrix ι ι ℝ))
    rw [transposeCLM_apply, transposeCLM_apply] at h0
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact eq_neg_of_add_eq_zero_left h0
  have hhalf : Pᵀ * P' = (1 / 2 : ℝ) • (Pᵀ * P' - (Pᵀ * P')ᵀ) := by
    rw [hskew, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  have hTt : Tᵀ = dexp A Y' * exp (-A) := by
    rw [hT, Matrix.transpose_mul, dexp_symm hAs hY's, exp_transpose_eq (neg_symm hAs)]
  have hSt : Sᵀ = exp (-(-B)) * dexp (-B) B' := by
    rw [hS, Matrix.transpose_mul, dexp_symm (neg_symm hBs) hB's, exp_transpose_eq hBs, neg_neg]
  have hdiff : Pᵀ * P' - (Pᵀ * P')ᵀ = (T - Tᵀ) - Pᵀ * (S - Sᵀ) * P := by
    have hPSP : (Pᵀ * S * P)ᵀ = Pᵀ * Sᵀ * P := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hΩ, Matrix.transpose_sub, hPSP, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hS2 : ‖S - Sᵀ‖ ≤ 2 * ‖frameL B B' - c • B‖ := by
    have h := norm_skew_le (C := -B) (W := B') (neg_symm hBs) (-2 * c)
    rw [← two_smul_frameL, frameL_neg hBs,
      show (2 : ℝ) • frameL B B' - (-2 * c) • -B = (2 : ℝ) • (frameL B B' - c • B) by
        rw [smul_neg, neg_mul, neg_smul, neg_neg, smul_sub, smul_smul], norm_smul,
      Real.norm_two] at h
    rw [hSt, hS, ← norm_neg, neg_sub, neg_neg]
    rw [neg_neg] at h
    exact h
  have hPΩ : P' = P * (Pᵀ * P') := by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
  rw [hPΩ, frob_norm_mul_orth_left hPP', hhalf, hdiff, norm_smul]
  have hc : ‖Pᵀ * (S - Sᵀ) * P‖ = ‖S - Sᵀ‖ := by
    have := frob_norm_conj_orth (O := Pᵀ) (A := S - Sᵀ) (by rw [Matrix.transpose_transpose]; exact hPP)
    rwa [Matrix.transpose_transpose] at this
  have := norm_sub_le (T - Tᵀ) (Pᵀ * (S - Sᵀ) * P)
  rw [hc] at this
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hTt, hT]
  rw [hTt, hT] at this
  nlinarith [norm_nonneg (T - Tᵀ - Pᵀ * (S - Sᵀ) * P)]

theorem norm_deriv_polar_le {g : Matrix ι ι ℝ} (hg : IsUnit g) {Y : ℝ → Matrix ι ι ℝ}
    {Y' : Matrix ι ι ℝ} {t : ℝ} (hY : HasDerivAt Y Y' t) (hs : ∀ s, (Y s)ᵀ = Y s) :
    ‖deriv (fun s => polar g (Y s)) t‖ ≤ 2 * ‖frameL (Y t) Y'‖ := by
  have h := norm_deriv_polar_le' hg hY hs 0
  have hT := norm_skew_le (C := Y t) (W := Y') (hs t) 0
  rw [zero_smul, sub_zero, ← two_smul_frameL, norm_smul, Real.norm_two] at hT
  rw [zero_smul, sub_zero, frameL_act hg hY hs,
    frob_norm_conj_orth (polar_transpose_mul hg (hs t))] at h
  linarith

theorem norm_polar_sub_le {g u x : Matrix ι ι ℝ} (hg : IsUnit g) (hu : uᵀ = u) (hx : xᵀ = x) :
    ‖polar g x - polar g u‖ ≤ 2 * pdist u x := by
  have hb : ∀ s ∈ Ico (0 : ℝ) 1, ‖deriv (fun z => polar g (geod u z x)) s‖ ≤ 2 * pdist u x :=
    fun s _ => by
      have h := norm_deriv_polar_le hg (hasDerivAt_geod u x s) (fun z => geod_transpose u z x)
      rwa [norm_frameL_geod hu x s] at h
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun z => polar g (geod u z x))
      (deriv (fun z => polar g (geod u z x)) s) (Icc 0 1) s := fun s _ =>
    ((hasDerivAt_polar hg (hasDerivAt_geod u x s)
      (fun z => geod_transpose u z x)).differentiableAt.hasDerivAt).hasDerivWithinAt
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 (right_mem_Icc.mpr zero_le_one)
  simp only [geod_at_one hu hx, geod_at_zero hu, sub_zero, mul_one] at this
  exact this

end Bost.Lafforgue.Geometry
