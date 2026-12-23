module

public import Bost.An.Conn.SmoothBounds

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn.Var
variable {H : Type} [Group H] {b : ℤ → H} {v : Path} {T : Finset ℤ}
  {φ : H → ℝ} {B : ℝ} {g : ℝ → ℝ}

def jumps (T : Finset ℤ) (b : ℤ → H) (φ : H → ℝ) (g : ℝ → ℝ) (v : Path) :=
  ∑ m ∈ T, g (v m) * (φ (b m) - φ (b (m+1)))

omit [Group H] in
theorem jumps_bound (hb : Tame b) (hv : Monotone v) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T)
    (hp : ∀ x, |φ x| ≤ B) (hc : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    |jumps T b φ g v| ≤ (∫ w, |deriv g w|) * (2*B) := by
  have hi : Integrable (deriv g) := (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs.deriv
  let J := fun i => φ (b i) - φ (b (i+1))
  have he (i : ℤ) : g (v i) * J i = -(∫ w, (Ioi (v i)).indicator (deriv g) w * J i) := by
    rw [integral_mul_const,integral_indicator measurableSet_Ioi,hs.integral_Ioi_deriv_eq hc,neg_mul,neg_neg]
  have hj (i : ℤ) : Integrable fun w => (Ioi (v i)).indicator (deriv g) w * J i :=
    (hi.indicator measurableSet_Ioi).mul_const _
  change |∑ i ∈ T, g (v i) * J i| ≤ _
  simp_rw [he]
  rw [Finset.sum_neg_distrib,abs_neg,← integral_finsetSum _ (fun i _ => hj i),← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (integrable_finsetSum _ (fun i _ => hj i)).abs (hi.abs.mul_const _) fun w => ?_)
  have h (i : ℤ) : (Ioi (v i)).indicator (deriv g) w * J i =
      deriv g w * (heav (w-v i) * J i) := by
    by_cases ht : v i < w <;> simp [heav,sub_pos,indicator,ht]
  simp_rw [h]
  rw [← Finset.mul_sum,abs_mul]
  exact mul_le_mul_of_nonneg_left (weighted_step_le hb hv heav_dist hT hp w) (abs_nonneg _)

omit [Group H] in
theorem jumps_sign_eq (T : Finset ℤ) (b : ℤ → H) (v : Path) (φ : H → ℝ) (g : ℝ → ℝ) (i : ℤ) :
    (∑ m ∈ T, (m-i).sign * g (v m) * (φ (b m)-φ (b (m+1)))) =
      jumps T (fun m => b (max m (i+1))) φ g v - jumps T (fun m => b (min m i)) φ g v := by
  rw [jumps,jumps,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases lt_trichotomy m i with h|h|h
  · rw [Int.sign_eq_neg_one_of_neg (by omega),max_eq_right (by omega : m ≤ i+1),
      max_eq_right (by omega : m+1 ≤ i+1),min_eq_left h.le,min_eq_left (by omega : m+1 ≤ i)]
    push_cast; ring
  · subst m; simp
  · rw [Int.sign_eq_one_of_pos (by omega),max_eq_left (by omega : i+1 ≤ m),
      max_eq_left (by omega : i+1 ≤ m+1),min_eq_right h.le,min_eq_right (by omega : i ≤ m+1)]
    push_cast; ring

omit [Group H] in
theorem jumps_sign_bound (hb : Tame b) (hv : Monotone v) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T)
    (hp : ∀ x, |φ x| ≤ B) (hc : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (i : ℤ) :
    |∑ m ∈ T, (m-i).sign * g (v m) * (φ (b m)-φ (b (m+1)))| ≤
      (∫ w, |deriv g w|) * (4*B) := by
  have h₁ (m : ℤ) (hm : b (max m (i+1)) ≠ b (max (m+1) (i+1))) : m ∈ T := by
    by_cases h : m ≤ i
    · exact False.elim (hm (by rw [max_eq_right (by omega : m ≤ i+1),max_eq_right (by omega : m+1 ≤ i+1)]))
    · rw [max_eq_left (by omega : i+1 ≤ m),max_eq_left (by omega : i+1 ≤ m+1)] at hm
      exact hT m hm
  have h₂ (m : ℤ) (hm : b (min m i) ≠ b (min (m+1) i)) : m ∈ T := by
    by_cases h : m < i
    · rw [min_eq_left h.le,min_eq_left (by omega : m+1 ≤ i)] at hm
      exact hT m hm
    · exact False.elim (hm (by rw [min_eq_right (by omega : i ≤ m),min_eq_right (by omega : i ≤ m+1)]))
  rw [jumps_sign_eq]
  exact (abs_sub _ _).trans ((add_le_add (jumps_bound (hb.trunc_ge _) hv h₁ hp hc hs)
    (jumps_bound (hb.trunc_le _) hv h₂ hp hc hs)).trans (le_of_eq (by ring)))

end Bost.An.Cn.Var
