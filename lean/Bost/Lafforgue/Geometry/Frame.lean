module

public import Bost.Lafforgue.Geometry.Log
public import Bost.Lafforgue.Geometry.Shc
public import Mathlib.Analysis.Normed.Operator.Mul

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob

namespace Bost.Lafforgue.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def mulLR (a b : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) a).comp ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)).flip b)

theorem mulLR_apply (a b W : Matrix ι ι ℝ) : mulLR a b W = a * W * b := by
  simp only [mulLR, Matrix.mul_assoc]
  rfl

noncomputable def frameL (A : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  (mulLR (NormedSpace.exp (-A)) (NormedSpace.exp (-A))).comp (dexp ((2 : ℝ) • A))

theorem frameL_apply (A W : Matrix ι ι ℝ) :
    frameL A W = NormedSpace.exp (-A) * dexp ((2 : ℝ) • A) W * NormedSpace.exp (-A) := by
  rw [frameL, ContinuousLinearMap.comp_apply, mulLR_apply]

theorem exp_neg_mul_exp (A : Matrix ι ι ℝ) :
    NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl A)), neg_add_cancel,
    NormedSpace.exp_zero]

theorem exp_mul_exp_neg (A : Matrix ι ι ℝ) :
    NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl A)), add_neg_cancel,
    NormedSpace.exp_zero]

theorem exp_two_smul (A : Matrix ι ι ℝ) :
    NormedSpace.exp ((2 : ℝ) • A) = NormedSpace.exp A * NormedSpace.exp A := by
  rw [two_smul, Matrix.exp_add_of_commute _ _ (Commute.refl A)]

theorem frameL_self (A : Matrix ι ι ℝ) : frameL A A = A := by
  rw [frameL_apply, dexp_of_commute ((Commute.refl A).smul_left (2 : ℝ)), exp_two_smul,
    Matrix.mul_assoc (NormedSpace.exp A), (Commute.refl A).exp_left.eq]
  simp only [← Matrix.mul_assoc]
  rw [exp_neg_mul_exp, Matrix.one_mul, Matrix.mul_assoc, exp_mul_exp_neg, Matrix.mul_one]

theorem frameL_zero (W : Matrix ι ι ℝ) : frameL 0 W = W := by
  rw [frameL_apply, smul_zero, dexp_zero, neg_zero, NormedSpace.exp_zero, Matrix.one_mul,
    Matrix.mul_one]

theorem frameL_symm {A W : Matrix ι ι ℝ} (hA : Aᵀ = A) (hW : Wᵀ = W) :
    (frameL A W)ᵀ = frameL A W := by
  have hA2 : ((2 : ℝ) • A)ᵀ = (2 : ℝ) • A := by rw [Matrix.transpose_smul, hA]
  have hneg : (-A)ᵀ = -A := by rw [Matrix.transpose_neg, hA]
  rw [frameL_apply, Matrix.transpose_mul, Matrix.transpose_mul, exp_transpose_eq hneg,
    dexp_symm hA2 hW, Matrix.mul_assoc]

theorem conj_mul_conj {O : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) (X Y Z : Matrix ι ι ℝ) :
    (O * X * Oᵀ) * (O * Y * Oᵀ) * (O * Z * Oᵀ) = O * (X * Y * Z) * Oᵀ := by
  have hc : ∀ M : Matrix ι ι ℝ, Oᵀ * (O * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hc]

noncomputable def ExpDiv (a b : ℝ) : ℝ := Real.exp (-a) * dd (2 * a) (2 * b) * Real.exp (-b)

theorem exp_dd_exp (a b : ℝ) :
    Real.exp (-a) * dd (2 * a) (2 * b) * Real.exp (-b) = shc (a - b) := by
  by_cases h : a = b
  · subst h
    rw [dd, ite_eq_left rfl, sub_self, shc_zero, ← Real.exp_add, ← Real.exp_add]
    rw [show -a + 2 * a + -a = 0 by ring, Real.exp_zero]
  · have hab : a - b ≠ 0 := sub_ne_zero.mpr h
    have h2 : 2 * a ≠ 2 * b := fun e => h (by linarith)
    have h2' : 2 * a - 2 * b ≠ 0 := sub_ne_zero.mpr h2
    rw [dd, ite_eq_right h2, shc_of_ne hab, Real.sinh_eq]
    have e1 : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * b) = Real.exp b * Real.exp b := by rw [← Real.exp_add]; ring_nf
    rw [e1, e2, Real.exp_neg, Real.exp_neg, Real.exp_neg (a - b), Real.exp_sub]
    have ha := Real.exp_pos a
    have hb := Real.exp_pos b
    field_simp

theorem neg_conj_diag {O : Matrix ι ι ℝ} (a : ι → ℝ) :
    -(O * Matrix.diagonal a * Oᵀ) = O * Matrix.diagonal (fun i => -a i) * Oᵀ := by
  rw [show Matrix.diagonal (fun i => -a i) = -Matrix.diagonal a by
    rw [Matrix.diagonal_neg], Matrix.mul_neg, Matrix.neg_mul]

theorem smul_conj_diag {O : Matrix ι ι ℝ} (c : ℝ) (a : ι → ℝ) :
    c • (O * Matrix.diagonal a * Oᵀ) = O * Matrix.diagonal (fun i => c * a i) * Oᵀ := by
  rw [show Matrix.diagonal (fun i => c * a i) = c • Matrix.diagonal a by
    ext i j
    by_cases h : i = j <;> simp [h], Matrix.mul_smul, Matrix.smul_mul]

theorem exp_conj_diag {O : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) (h2 : O * Oᵀ = 1) (a : ι → ℝ) :
    NormedSpace.exp (O * Matrix.diagonal a * Oᵀ) =
      O * Matrix.diagonal (fun i => Real.exp (a i)) * Oᵀ := by
  rw [exp_conj_orth h1 h2, exp_diagonal_real]

theorem frameL_spectral {O : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) (h2 : O * Oᵀ = 1) (a : ι → ℝ)
    (W : Matrix ι ι ℝ) : frameL (O * Matrix.diagonal a * Oᵀ) W =
      O * Matrix.of (fun k l => shc (a k - a l) * (Oᵀ * W * O) k l) * Oᵀ := by
  rw [frameL_apply, neg_conj_diag, exp_conj_diag h1 h2, smul_conj_diag, dexp_spectral h1 h2,
    conj_mul_conj h1]
  congr 1
  congr 1
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, ← exp_dd_exp]
  ring

theorem frob_norm_le_of_entry {X Y : Matrix ι ι ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k l, |X k l| ≤ C * |Y k l|) : ‖X‖ ≤ C * ‖Y‖ := by
  have hsq : ‖X‖ ^ 2 ≤ (C * ‖Y‖) ^ 2 := by
    rw [mul_pow, frob_norm_sq, frob_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← sq_abs (X k l), ← sq_abs (Y k l), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h k l) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).mp hsq

theorem conj_norm_le_of_mult {O : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) {m m' : ι → ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ k l, |m k l| ≤ C * |m' k l|) (X : Matrix ι ι ℝ) :
    ‖O * Matrix.of (fun k l => m k l * X k l) * Oᵀ‖ ≤
      C * ‖O * Matrix.of (fun k l => m' k l * X k l) * Oᵀ‖ := by
  rw [frob_norm_conj_orth h1, frob_norm_conj_orth h1]
  refine frob_norm_le_of_entry hC fun k l => ?_
  simp only [Matrix.of_apply, abs_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h k l) (abs_nonneg _)

theorem norm_le_frameL {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (W : Matrix ι ι ℝ) :
    ‖W‖ ≤ ‖frameL A W‖ := by
  obtain ⟨O, a, h1, h2, hAO, -⟩ := eq_orthogonal_diag hA
  rw [hAO, frameL_spectral h1 h2]
  have := conj_norm_le_of_mult h1 (m := fun _ _ => 1) (m' := fun k l => shc (a k - a l))
    zero_le_one (fun k l => by
      rw [one_mul, abs_one, abs_of_pos (shc_pos _)]
      exact one_le_shc _) (Oᵀ * W * O)
  simp only [one_mul] at this
  rwa [show Matrix.of (fun k l => (Oᵀ * W * O) k l) = Oᵀ * W * O from rfl, conj_conj h2] at this

theorem frameL_smul_le {A : Matrix ι ι ℝ} (hA : Aᵀ = A) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (W : Matrix ι ι ℝ) : ‖frameL (t • A) W‖ ≤ ‖frameL A W‖ := by
  obtain ⟨O, a, h1, h2, hAO, -⟩ := eq_orthogonal_diag hA
  rw [hAO, smul_conj_diag, frameL_spectral h1 h2, frameL_spectral h1 h2]
  have := conj_norm_le_of_mult h1 (m := fun k l => shc (t * a k - t * a l))
    (m' := fun k l => shc (a k - a l)) zero_le_one (fun k l => by
      rw [one_mul, abs_of_pos (shc_pos _), abs_of_pos (shc_pos _), ← mul_sub]
      apply shc_le_shc
      rw [abs_mul, abs_of_nonneg ht0]
      exact mul_le_of_le_one_left (abs_nonneg _) ht1) (Oᵀ * W * O)
  rwa [one_mul] at this

theorem frob_norm_sq_conj_diag {O : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) (a : ι → ℝ) :
    ‖O * Matrix.diagonal a * Oᵀ‖ ^ 2 = ∑ i, a i ^ 2 := by
  rw [frob_norm_conj_orth h1, frob_norm_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ (Ne.symm hj)]; ring)
    (fun h => absurd (Finset.mem_univ i) h), Matrix.diagonal_apply_eq]

theorem abs_sub_le_sqrt_two_norm {O : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) (a : ι → ℝ) (k l : ι) :
    |a k - a l| ≤ Real.sqrt 2 * ‖O * Matrix.diagonal a * Oᵀ‖ := by
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg (O * Matrix.diagonal a * Oᵀ)),
    ← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  rw [frob_norm_sq_conj_diag h1, sq_abs]
  by_cases hkl : k = l
  · subst hkl
    rw [sub_self, sq, mul_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · have hsum : a k ^ 2 + a l ^ 2 ≤ ∑ i, a i ^ 2 := by
      rw [← Finset.sum_pair (f := fun i => a i ^ 2) hkl]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => sq_nonneg _)
    nlinarith [sq_nonneg (a k + a l)]

theorem frameL_le_ratio {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (hA0 : A ≠ 0) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) (W : Matrix ι ι ℝ) :
    ‖frameL A W‖ ≤ t * Real.sinh (Real.sqrt 2 * ‖A‖) / Real.sinh (Real.sqrt 2 * (t * ‖A‖)) *
      ‖frameL (t • A) W‖ := by
  obtain ⟨O, a, h1, h2, hAO, -⟩ := eq_orthogonal_diag hA
  have hc : 0 < Real.sqrt 2 * ‖A‖ := mul_pos (by norm_num) (norm_pos_iff.mpr hA0)
  have hK : 0 ≤ t * Real.sinh (Real.sqrt 2 * ‖A‖) / Real.sinh (Real.sqrt 2 * (t * ‖A‖)) := by
    apply div_nonneg (mul_nonneg ht0.le (Real.sinh_nonneg_iff.mpr hc.le))
    exact Real.sinh_nonneg_iff.mpr (by positivity)
  rw [hAO] at hc hK ⊢
  rw [smul_conj_diag, frameL_spectral h1 h2, frameL_spectral h1 h2]
  refine conj_norm_le_of_mult h1 hK (fun k l => ?_) (Oᵀ * W * O)
  rw [abs_of_pos (shc_pos _), abs_of_pos (shc_pos _), ← mul_sub,
    show Real.sqrt 2 * (t * ‖O * Matrix.diagonal a * Oᵀ‖) =
      t * (Real.sqrt 2 * ‖O * Matrix.diagonal a * Oᵀ‖) by ring]
  exact shc_le_ratio_mul_shc ht0 ht1 hc (abs_sub_le_sqrt_two_norm h1 a k l)

theorem frameL_of_exp_eq {Y Γ : ℝ → Matrix ι ι ℝ} {Y' Γ' : Matrix ι ι ℝ} {t : ℝ}
    (hY : HasDerivAt Y Y' t) (hΓ : HasDerivAt Γ Γ' t)
    (h : ∀ s, NormedSpace.exp ((2 : ℝ) • Y s) = Γ s) :
    frameL (Y t) Y' = (1 / 2 : ℝ) • (NormedSpace.exp (-Y t) * Γ' * NormedSpace.exp (-Y t)) := by
  have h2 : HasDerivAt (fun s => (2 : ℝ) • Y s) ((2 : ℝ) • Y') t := hY.const_smul (2 : ℝ)
  have := dexp_deriv_of_exp_eq h2 hΓ h
  rw [map_smul] at this
  rw [frameL_apply, ← this, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num

end Bost.Lafforgue.Geometry
