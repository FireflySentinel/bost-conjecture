import Bost.An.Conn.Path
import Bost.An.Pf

/-! # The banded part of the curvature -/
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] (L : WordLen H)

theorem K0_symm (r : ℝ) (x y : H) : K0 L r x y = K0 L r y x := by
  unfold K0
  rw [← L.len_inv (x⁻¹ * y), mul_inv_rev, inv_inv]

theorem K0J_symm (r : ℝ) (b : ℤ → H) (i j : ℤ) : K0J L r b i j = K0J L r b j i := by
  unfold K0J
  rw [K0_symm L r (b i) (b j), K0_symm L r (b i) (b (j + 1)),
    K0_symm L r (b (i + 1)) (b j), K0_symm L r (b (i + 1)) (b (j + 1))]
  ring

theorem K0J_abs {r : ℝ} (hr : 0 < r) (b : ℤ → H) (i j : ℤ) :
    |K0J L r b i j| ≤ 2 / r * ell L b i := by
  have h (y : H) := abs_dscore_le (L := L) hr y (b i) (b (i + 1))
  have he : K0J L r b i j = dscore L r (b j) (b i) (b (i+1)) -
      dscore L r (b (j+1)) (b i) (b (i+1)) := by unfold K0J K0 dscore; ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans ?_)
  unfold ell
  field_simp
  linarith

theorem rawM_skew (r d : ℝ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i j : ℤ) :
    rawM L r d v b s i j = -rawM L r d v b s j i := by
  unfold rawM
  rw [K0J_symm L r b j i, ← neg_sub j i, Int.sign_neg, Int.cast_neg, ← neg_sub (v j) (v i), Us_neg]
  ring

theorem rawM_factor {d : ℝ} (hd : 0 < d) {v : ℤ → ℝ} (hv : Monotone v)
    (i j : ℤ) : |Us d ((j - i).sign : ℝ) (v j - v i)| ≤ 1 ∧
      (Us d ((j - i).sign : ℝ) (v j - v i) ≠ 0 → |v i - v j| ≤ 2 * d) := by
  by_cases he : v j = v i
  · rw [he, sub_self, Us, zero_div, lag_zero, sub_zero, abs_zero]
    refine ⟨?_, fun _ => by positivity⟩
    rcases lt_trichotomy j i with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg (sub_neg.mpr h)]; norm_num
    · simp [h]
    · rw [Int.sign_eq_one_of_pos (sub_pos.mpr h)]; norm_num
  have he' : ((j - i).sign : ℝ) = Real.sign (v j - v i) := by
    rcases lt_or_gt_of_ne he with h | h
    · rw [Real.sign_of_neg (sub_neg.mpr h), Int.sign_eq_neg_one_of_neg
        (sub_neg.mpr (lt_of_not_ge fun h' => h.not_ge (hv h')))]
      norm_num
    · rw [Real.sign_of_pos (sub_pos.mpr h), Int.sign_eq_one_of_pos
        (sub_pos.mpr (lt_of_not_ge fun h' => h.not_ge (hv h')))]
      norm_num
  rw [he', ← U, abs_sub_comm]
  exact ⟨U_abs hd _, fun h => le_of_not_gt fun ht => h (U_supp hd ht.le)⟩

theorem rawM_le {r d : ℝ} (hr : 0 < r) (hd : 0 < d) {v : ℤ → ℝ} (hv : Monotone v)
    (b : ℤ → H) (s : ℝ) (i j : ℤ) : |rawM L r d v b s i j| ≤ 2 / r * ell L b i := by
  simp only [rawM, abs_mul]
  have h₁ := mul_le_mul (abs_psi_le (v i - s)) (abs_psi_le (v j - s)) (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul h₁ (rawM_factor hd hv i j).1 (abs_nonneg _) (by norm_num)
  simpa using mul_le_mul h₂ (K0J_abs L hr b i j) (abs_nonneg _) (by norm_num)

theorem rawM_band {r n : ℝ} (hr : 0 < r) (hn : 0 < n) {v : ℤ → ℝ} (hv : Monotone v)
    (b : ℤ → H) (s : ℝ) (i j : ℤ) (h : n * rawM L r (r / n) v b s i j ≠ 0) :
    n * |v i - v j| / r ≤ 2 := by
  have h' := (rawM_factor (div_pos hr hn) hv i j).2 (fun hz => h (by simp [rawM, hz]))
  rw [div_le_iff₀ hr]
  rw [← mul_div_assoc, le_div_iff₀ hn] at h'
  rwa [mul_comm n]

end Bost.An.Cn

open MeasureTheory
namespace Bost.An.Cn
variable {H : Type} [Group H] (L : WordLen H)

theorem Hs_deriv (d σ x y : ℝ) :
    HasDerivAt (Hs d σ x) (psi y * Us d σ (y-x)) y := by
  let F := fun w => psi w * Us d σ (w-x)
  have hF : Continuous F := psi_cont.mul ((Us_cont _ _).comp (continuous_id.sub continuous_const))
  have hi : Integrable F := hF.integrable_of_hasCompactSupport psi_supp.mul_right
  have he (t : ℝ) : (∫ w in Set.Iic t, F w) = (∫ w in 0..t, F w) + ∫ w in Set.Iic 0, F w :=
    sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn)
  have h : HasDerivAt (fun t => ∫ w in Set.Iic t, F w) (F y) y := by
    rw [show (fun t => ∫ w in Set.Iic t, F w) = (fun t => (∫ w in 0..t, F w) + ∫ w in Set.Iic 0, F w) from funext he]
    exact (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).add_const _
  exact h.sub_const _

theorem raw_finite {b : ℤ → H} (hb : Tame b) (r : ℝ) (i : ℤ) (F : ℤ → ℝ) :
    (Function.support fun m => K0J L r b i m * F m).Finite := by
  refine Set.Finite.subset hb fun m hm he => ?_
  exact hm (by simp [K0J, he])

theorem raw_partial {b : ℤ → H} (hb : Tame b) (r d : ℝ) (v : ℤ → ℝ) (s : ℝ)
    {i j : ℤ} (hij : i ≠ j) :
    Conn.pd (fun v => raw L r d v b s i) j v = -(1 / 2) * rawM L r d v b s i j := by
  classical
  let F := fun (m : ℤ) (t : ℝ) => K0J L r b i m * Hs d ((m-i).sign : ℝ) (v i - s) (t-s)
  let T := insert j (Set.Finite.toFinset (show {m | b m ≠ b (m+1)}.Finite from hb))
  have he (t : ℝ) : raw L r d (Function.update v j t) b s i =
      -(1/2) * psi (v i - s) * (F j t + ∑ m ∈ T.erase j, F m (v m)) := by
    unfold raw
    rw [Function.update_of_ne hij, finsum_eq_sum_of_support_subset (s := T),
      ← Finset.add_sum_erase _ _ (show j ∈ T from Finset.mem_insert_self _ _),
      Function.update_self]
    · congr 2
      exact Finset.sum_congr rfl fun m hm => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hm).1]
    · intro m hm
      apply Finset.mem_insert_of_mem
      rw [Set.Finite.mem_toFinset]
      intro he
      exact hm (by simp [K0J, he])
  have h : HasDerivAt (F j)
      (K0J L r b i j * (psi (v j - s) * Us d ((j-i).sign : ℝ) ((v j-s)-(v i-s)))) (v j) :=
    ((Hs_deriv d ((j-i).sign : ℝ) (v i-s) (v j-s)).comp_sub_const (v j) s).const_mul _
  unfold Conn.pd
  simp_rw [he]
  rw [((h.add_const _).const_mul _).deriv, sub_sub_sub_cancel_right, rawM]
  ring

theorem raw_curvature {b : ℤ → H} (hb : Tame b) (r d : ℝ) (v : ℤ → ℝ) (s : ℝ) (i j : ℤ) :
    Conn.pd (fun w => raw L r d w b s j) i v - Conn.pd (fun w => raw L r d w b s i) j v =
      rawM L r d v b s i j := by
  by_cases h : i = j
  · subst j
    rw [sub_self]
    linarith [rawM_skew L r d v b s i i]
  rw [raw_partial L hb r d v s (Ne.symm h), raw_partial L hb r d v s h, rawM_skew L r d v b s j i]
  ring

end Bost.An.Cn

namespace Bost.An.Cn
variable {H : Type} [Group H] (L : WordLen H)

/-- The estimate (4.16) for arbitrary lists of observation times. -/
theorem raw_product {r n : ℝ} (hr : 1 ≤ r) (hn : 0 < n)
    {v : ℤ → ℝ} (hv : Monotone v) (b : ℤ → H) (ss : List ℝ) (I : Finset ℤ)
    (hI : I.card = 2 * ss.length) :
    |((ss.map fun s => Gr.twoForm fun i j => n * rawM L r (r / n) v b s i j).foldr
      (· * ·) 1 : Gr ℝ) I| ≤
      (√2 * r ^ (-(1 / 4) : ℝ) * Lk n I.card) ^ I.card * Wt L n r v b I := by
  have hr' : 0 < r := by linarith
  let N := fun s i j => n * rawM L r (r / n) v b s i j
  have hN (s : ℝ) (i j : ℤ) : N s i j = -N s j i := by
    unfold N
    rw [rawM_skew L r (r / n) v b s i j, mul_neg]
  have hc (s : ℝ) (i j : ℤ) : |N s i j| ≤ 2 * n / r * ell L b i := by
    unfold N
    rw [abs_mul, abs_of_pos hn]
    exact (mul_le_mul_of_nonneg_left (rawM_le L hr' (div_pos hr' hn) hv b s i j) hn.le).trans
      (by exact le_of_eq (by ring))
  have h := abs_prod_curv_le L hn hr v b ss I hI (fun _ => (0 : ℝ)) (ε := 0)
    le_rfl (by simp) (fun _ => 0) (κ := 0) le_rfl (fun _ _ _ _ _ => by simp) N
    (C := 2) (by norm_num) (fun s _ i _ j _ => hN s i j) (fun s _ i _ j _ => hc s i j)
    (fun s _ i _ j _ => rawM_band L hr' hn hv b s i j) N (by simp)
  simpa only [zero_add, one_mul, N] using h

end Bost.An.Cn
