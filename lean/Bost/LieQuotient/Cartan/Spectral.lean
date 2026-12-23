module

public import Bost.LieQuotient.Cartan.Killing
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Matrix

namespace Bost.LieQuotient.Cartan

variable {n : ℕ}

theorem apply_eq_sum (L : Vec n →L[ℝ] Vec n) (x : Vec n) (m : Fin n) :
    L x m = ∑ a, x a * L (Pi.single a 1) m := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp [map_sum, map_smul, Finset.sum_apply]

theorem sum_sq_mulVec {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (v : Vec n) :
    ∑ i, (U *ᵥ v) i ^ 2 = ∑ i, v i ^ 2 := by
  have h : ∀ w : Vec n, ∑ i, w i ^ 2 = w ⬝ᵥ w := fun w => by simp [dotProduct, sq]
  rw [h, h, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, one_mulVec]

theorem sum_sq_row {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (L : Vec n →L[ℝ] Vec n)
    (m : Fin n) : ∑ i, L (U i) m ^ 2 = ∑ a, L (Pi.single a 1) m ^ 2 := by
  have h : ∀ i, L (U i) m = (U *ᵥ fun a => L (Pi.single a 1) m) i := fun i => by
    rw [apply_eq_sum]; rfl
  simp only [h]
  exact sum_sq_mulVec hU _

theorem sum3_swap (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem inv_eq_transpose {V : GL (Fin n) ℝ}
    (hV : (↑V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (↑V : Matrix (Fin n) (Fin n) ℝ) = 1) :
    (↑V⁻¹ : Matrix (Fin n) (Fin n) ℝ) = (↑V : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
  calc (↑V⁻¹ : Matrix (Fin n) (Fin n) ℝ)
      = (↑V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (↑V : Matrix (Fin n) (Fin n) ℝ) *
          (↑V⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by rw [hV, Matrix.one_mul]
    _ = (↑V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem hs_rho_orth {V : GL (Fin n) ℝ}
    (hV : (↑V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (↑V : Matrix (Fin n) (Fin n) ℝ) = 1)
    (c : Br n) : hs (rho V c) = hs c := by
  have hrow : ∀ i : Fin n, (↑V⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1 =
      (↑V : Matrix (Fin n) (Fin n) ℝ) i := by
    intro i
    rw [inv_eq_transpose hV]
    funext a
    simp [mulVec, dotProduct, Pi.single_apply]
  simp only [hs, rho_apply, hrow, sum_sq_mulVec hV]
  calc ∑ i, ∑ j, ∑ m,
        c ((↑V : Matrix (Fin n) (Fin n) ℝ) i) ((↑V : Matrix (Fin n) (Fin n) ℝ) j) m ^ 2
      = ∑ i, ∑ m, ∑ b, c ((↑V : Matrix (Fin n) (Fin n) ℝ) i) (Pi.single b 1) m ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => sum_sq_row hV _ m
    _ = ∑ m, ∑ b, ∑ i, c ((↑V : Matrix (Fin n) (Fin n) ℝ) i) (Pi.single b 1) m ^ 2 :=
        sum3_swap _
    _ = ∑ m, ∑ b, ∑ a, c (Pi.single a 1) (Pi.single b 1) m ^ 2 := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
        simpa using sum_sq_row hV (c.flip (Pi.single b 1)) m
    _ = ∑ a, ∑ b, ∑ m, c (Pi.single a 1) (Pi.single b 1) m ^ 2 :=
        Finset.sum_comm.trans (sum3_swap _).symm

theorem br_ext {d d' : Br n}
    (h : ∀ i j m, d (Pi.single i 1) (Pi.single j 1) m = d' (Pi.single i 1) (Pi.single j 1) m) :
    d = d' := by
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => funext fun m => ?_
  rw [apply_eq_sum (d x), apply_eq_sum (d' x)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 := apply_eq_sum (d.flip (Pi.single b 1)) x m
  have h2 := apply_eq_sum (d'.flip (Pi.single b 1)) x m
  simp only [ContinuousLinearMap.flip_apply] at h1 h2
  rw [h1, h2]
  simp only [h]

noncomputable def diagGL (q : Fin n → ℝ) (hq : ∀ i, q i ≠ 0) : GL (Fin n) ℝ where
  val := diagonal q
  inv := diagonal q⁻¹
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp [hq i]
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp [hq i]

theorem rho_diagGL (q : Fin n → ℝ) (hq : ∀ i, q i ≠ 0) (d : Br n) (i j m : Fin n) :
    rho (diagGL q hq) d (Pi.single i 1) (Pi.single j 1) m =
      q m * (q i)⁻¹ * (q j)⁻¹ * d (Pi.single i 1) (Pi.single j 1) m := by
  have hk : ∀ k, (↑(diagGL q hq)⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single k 1 =
      (q k)⁻¹ • (Pi.single k 1 : Vec n) := by
    intro k
    funext a
    change (diagonal q⁻¹ *ᵥ Pi.single k 1) a = _
    rw [mulVec_diagonal]
    by_cases hak : a = k
    · subst hak; simp
    · simp [hak]
  rw [rho_apply, hk, hk]
  change (diagonal q *ᵥ _) m = _
  rw [mulVec_diagonal]
  simp only [map_smul, _root_.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem exists_orth_diag {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ V : GL (Fin n) ℝ,
      (↑V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (↑V : Matrix (Fin n) (Fin n) ℝ) = 1 ∧
      A = (↑V : Matrix (Fin n) (Fin n) ℝ) * diagonal hA.eigenvalues *
        (↑V⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
  have hU := hA.eigenvectorUnitary.2
  refine ⟨⟨hA.eigenvectorUnitary, star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ),
    Unitary.mul_star_self_of_mem hU, Unitary.star_mul_self_of_mem hU⟩, ?_, ?_⟩
  · have h := Unitary.star_mul_self_of_mem hU
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  · conv_lhs => rw [hA.spectral_theorem]
    simp [RCLike.ofReal_real_eq_id]

theorem exists_transpose_of_min (c : Br n) (hK : (killingMat c).det ≠ 0)
    (hmin : ∀ g : GL (Fin n) ℝ, |(g : Matrix (Fin n) (Fin n) ℝ).det| = 1 → hs c ≤ hs (rho g c))
    (g : GL (Fin n) ℝ) (hg : rho g c = c) :
    ∃ h : GL (Fin n) ℝ, (h : Matrix (Fin n) (Fin n) ℝ) = (g : Matrix (Fin n) (Fin n) ℝ)ᵀ ∧
      rho h c = c := by
  have hdet := abs_det_eq_one_of_rho_eq hK hg
  have hPsd := posSemidef_conjTranspose_mul_self (g : Matrix (Fin n) (Fin n) ℝ)
  have hgT : (g : Matrix (Fin n) (Fin n) ℝ)ᴴ = (g : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
    conjTranspose_eq_transpose_of_trivial _
  obtain ⟨V, hV, hPV⟩ := exists_orth_diag hPsd.1
  have hev0 : ∀ i, 0 ≤ hPsd.1.eigenvalues i := hPsd.eigenvalues_nonneg
  generalize hPsd.1.eigenvalues = ev at hPV hev0
  rw [hgT] at hPV
  have hprod : ∏ i, ev i = 1 := by
    have h1 : ((g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ)).det = 1 := by
      rw [det_mul, det_transpose, ← sq, ← sq_abs, hdet, one_pow]
    rwa [hPV, det_units_conj, det_diagonal] at h1
  have hev : ∀ i, ev i ≠ 0 := fun i h0 => by
    have h1 := Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [hprod] at h1
    exact one_ne_zero h1
  obtain ⟨s, hs0, hs4⟩ : ∃ s : Fin n → ℝ, (∀ i, 0 < s i) ∧ ∀ i, s i ^ 4 = ev i := by
    refine ⟨fun i => Real.sqrt (Real.sqrt (ev i)), fun i => Real.sqrt_pos.2 (Real.sqrt_pos.2
      (lt_of_le_of_ne (hev0 i) (Ne.symm (hev i)))), fun i => ?_⟩
    show Real.sqrt (Real.sqrt (ev i)) ^ 4 = ev i
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (hev0 i)]
  have hsne : ∀ i, s i ≠ 0 := fun i => (hs0 i).ne'
  set W := diagGL s hsne with hW
  set H := V * W * V⁻¹ with hH
  obtain ⟨a, ha⟩ : ∃ a : Fin n → Fin n → Fin n → ℝ, ∀ i j m,
      rho V⁻¹ c (Pi.single i 1) (Pi.single j 1) m = a i j m := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → Fin n → Fin n → ℝ, ∀ i j m,
      s m * (s i)⁻¹ * (s j)⁻¹ = r i j m := ⟨_, fun _ _ _ => rfl⟩
  have hWpow : ∀ k : ℕ, W ^ k = diagGL (fun i => s i ^ k) (fun i => pow_ne_zero k (hsne i)) :=
    fun k => Units.ext (by rw [Units.val_pow_eq_pow_val]; exact diagonal_pow s k)
  have hWk : ∀ (k : ℕ) (i j m : Fin n),
      rho (W ^ k) (rho V⁻¹ c) (Pi.single i 1) (Pi.single j 1) m = r i j m ^ k * a i j m := by
    intro k i j m
    rw [hWpow, rho_diagGL, ha, ← hr, mul_pow, mul_pow, inv_pow, inv_pow]
  have hHk : ∀ k : ℕ,
      hs (rho (H ^ k) c) = ∑ i, ∑ j, ∑ m, (r i j m ^ k * a i j m) ^ 2 := by
    intro k
    rw [hH, conj_pow, rho_mul, rho_mul, hs_rho_orth hV]
    simp only [hs, hWk]
  have hWmat : (↑W : Matrix (Fin n) (Fin n) ℝ) = diagonal s := rfl
  have hHmat : (↑H : Matrix (Fin n) (Fin n) ℝ) = (↑V : Matrix (Fin n) (Fin n) ℝ) *
      (↑W : Matrix (Fin n) (Fin n) ℝ) * (↑V⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hH, Units.val_mul, Units.val_mul]
  have hHT : (↑H : Matrix (Fin n) (Fin n) ℝ)ᵀ = (↑H : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hHmat, hWmat, inv_eq_transpose hV, transpose_mul, transpose_mul, transpose_transpose,
      diagonal_transpose, Matrix.mul_assoc]
  have hH4 : (↑(H ^ 4) : Matrix (Fin n) (Fin n) ℝ) =
      (↑g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (↑g : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hH, conj_pow, hWpow, Units.val_mul, Units.val_mul, hPV]
    congr 2
    exact diagonal_eq_diagonal_iff.2 hs4
  have hH4' : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      (↑H : Matrix (Fin n) (Fin n) ℝ) * ((↑H : Matrix (Fin n) (Fin n) ℝ) *
        ((↑H : Matrix (Fin n) (Fin n) ℝ) * ((↑H : Matrix (Fin n) (Fin n) ℝ) * X))) =
        (↑g : Matrix (Fin n) (Fin n) ℝ)ᵀ * ((↑g : Matrix (Fin n) (Fin n) ℝ) * X) := by
    intro X
    rw [← Matrix.mul_assoc (↑g : Matrix (Fin n) (Fin n) ℝ)ᵀ, ← hH4, pow_succ', pow_succ',
      pow_succ', pow_one]
    simp only [Units.val_mul, Matrix.mul_assoc]
  have hO : (↑(H ^ 2 * g⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (↑(H ^ 2 * g⁻¹) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    simp only [sq, Units.val_mul, transpose_mul, hHT, Matrix.mul_assoc]
    rw [hH4', Units.mul_inv, Matrix.mul_one, ← transpose_mul, Units.mul_inv, transpose_one]
  have hT0 : hs c = ∑ i, ∑ j, ∑ m, (r i j m ^ 0 * a i j m) ^ 2 := by
    rw [← hHk, pow_zero, rho_one]
  have hT2 : hs c = ∑ i, ∑ j, ∑ m, (r i j m ^ 2 * a i j m) ^ 2 := by
    rw [← hHk, show H ^ 2 = H ^ 2 * g⁻¹ * g by group, rho_mul, hg, hs_rho_orth hO]
  have hdetH : |(↑H : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
    have hp : ∏ i, s i = 1 := by
      refine (pow_eq_one_iff_of_nonneg (Finset.prod_nonneg fun i _ => (hs0 i).le)
        (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
      rw [← Finset.prod_pow, ← hprod]
      exact Finset.prod_congr rfl fun i _ => hs4 i
    rw [hHmat, det_units_conj, hWmat, det_diagonal, hp, abs_one]
  have hT1 : hs c ≤ ∑ i, ∑ j, ∑ m, (r i j m ^ 1 * a i j m) ^ 2 := by
    rw [← hHk, pow_one]
    exact hmin H hdetH
  have hsum : ∑ i, ∑ j, ∑ m, (r i j m ^ 2 * a i j m - a i j m) ^ 2 =
      ∑ i, ∑ j, ∑ m, (r i j m ^ 2 * a i j m) ^ 2 -
        2 * ∑ i, ∑ j, ∑ m, (r i j m ^ 1 * a i j m) ^ 2 +
          ∑ i, ∑ j, ∑ m, (r i j m ^ 0 * a i j m) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hzero : ∑ i, ∑ j, ∑ m, (r i j m ^ 2 * a i j m - a i j m) ^ 2 = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun m _ => sq_nonneg _)
    rw [hsum, ← hT0, ← hT2]
    linarith
  have key : ∀ i j m, r i j m ^ 2 * a i j m = a i j m := by
    intro i j m
    have hn3 : ∀ i j, 0 ≤ ∑ m, (r i j m ^ 2 * a i j m - a i j m) ^ 2 :=
      fun i j => Finset.sum_nonneg fun m _ => sq_nonneg _
    have hn2 : ∀ i, 0 ≤ ∑ j, ∑ m, (r i j m ^ 2 * a i j m - a i j m) ^ 2 :=
      fun i => Finset.sum_nonneg fun j _ => hn3 i j
    have e1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hn2 i).1 hzero i (Finset.mem_univ _)
    have e2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hn3 i j).1 e1 j (Finset.mem_univ _)
    have e3 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => sq_nonneg
      (r i j m ^ 2 * a i j m - a i j m)).1 e2 m (Finset.mem_univ _)
    exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e3)
  have hfix : rho (W ^ 4) (rho V⁻¹ c) = rho V⁻¹ c := by
    refine br_ext fun i j m => ?_
    rw [hWk, ha]
    calc r i j m ^ 4 * a i j m = r i j m ^ 2 * (r i j m ^ 2 * a i j m) := by ring
      _ = a i j m := by rw [key, key]
  refine ⟨H ^ 4 * g⁻¹, ?_, ?_⟩
  · rw [Units.val_mul, hH4, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · have hginv : rho g⁻¹ c = c := by
      conv_lhs => rw [← hg]
      rw [← rho_mul, inv_mul_cancel, rho_one]
    rw [rho_mul, hginv, hH, conj_pow, rho_mul, rho_mul, hfix, ← rho_mul, mul_inv_cancel, rho_one]

theorem rho_expGL_smul_of_symm (c : Br n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (h : rho (expGL A) c = c) (t : ℝ) : rho (expGL (t • A)) c = c := by
  have hHerm : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hA]
  obtain ⟨V, hV, hAV⟩ := exists_orth_diag hHerm
  generalize hHerm.eigenvalues = μ at hAV
  have hexp : ∀ u : ℝ, expGL (u • A) =
      V * diagGL (fun i => Real.exp (u * μ i)) (fun i => (Real.exp_pos _).ne') * V⁻¹ := by
    intro u
    refine Units.ext ?_
    change NormedSpace.exp (u • A) = (↑V : Matrix (Fin n) (Fin n) ℝ) *
      diagonal (fun i => Real.exp (u * μ i)) * (↑V⁻¹ : Matrix (Fin n) (Fin n) ℝ)
    rw [hAV, show u • ((↑V : Matrix (Fin n) (Fin n) ℝ) * diagonal μ *
        (↑V⁻¹ : Matrix (Fin n) (Fin n) ℝ)) = (↑V : Matrix (Fin n) (Fin n) ℝ) *
          diagonal (u • μ) * (↑V⁻¹ : Matrix (Fin n) (Fin n) ℝ) by
        rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul],
      Matrix.exp_units_conj, Matrix.exp_diagonal,
      show NormedSpace.exp (u • μ) = fun i => Real.exp (u * μ i) from
        funext fun i => by rw [Real.exp_eq_exp_ℝ]; simp]
  have hE : ∀ (u : ℝ) (i j m : Fin n), Real.exp (u * μ m) * (Real.exp (u * μ i))⁻¹ *
      (Real.exp (u * μ j))⁻¹ = Real.exp (u * (μ m - μ i - μ j)) := by
    intro u i j m
    rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h1 : rho (diagGL (fun i => Real.exp (1 * μ i)) (fun i => (Real.exp_pos _).ne'))
      (rho V⁻¹ c) = rho V⁻¹ c := by
    rw [← one_smul ℝ A, hexp] at h
    conv_rhs => rw [← h]
    rw [← rho_mul, ← rho_mul]
    congr 1
    group
  have ht : rho (diagGL (fun i => Real.exp (t * μ i)) (fun i => (Real.exp_pos _).ne'))
      (rho V⁻¹ c) = rho V⁻¹ c := by
    refine br_ext fun i j m => ?_
    have h2 := congrArg (fun d : Br n => d (Pi.single i 1) (Pi.single j 1) m) h1
    simp only [rho_diagGL, hE] at h2 ⊢
    by_cases h0 : rho V⁻¹ c (Pi.single i 1) (Pi.single j 1) m = 0
    · rw [h0, mul_zero]
    · have h3 : Real.exp (1 * (μ m - μ i - μ j)) = 1 := by
        have h4 := mul_right_cancel₀ h0 (h2.trans (one_mul _).symm)
        exact h4
      rw [Real.exp_eq_one_iff, one_mul] at h3
      rw [h3, mul_zero, Real.exp_zero, one_mul]
  rw [hexp, rho_mul, rho_mul, ht, ← rho_mul, mul_inv_cancel, rho_one]

end Bost.LieQuotient.Cartan
