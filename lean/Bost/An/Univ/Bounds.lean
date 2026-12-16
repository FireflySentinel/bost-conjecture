import Bost.An.Univ

/-!
Each occurrence of H splits into the two terms Ω and -1.
We count with multiplicities, before collection or cancellation.
-/

noncomputable section
namespace Bost.An.Univ

def count : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | n + 2 => count (n + 1) +
      ∑ i ∈ Finset.range (n + 1), count (min i n) * count (n - i)
termination_by n => n
decreasing_by all_goals omega

private theorem cat_step (n : ℕ) : catalan n ≤ catalan (n + 1) := by
  rw [catalan_succ']
  simpa using (Finset.single_le_sum (f := fun ij : ℕ × ℕ => catalan ij.1 * catalan ij.2)
    (fun _ _ => Nat.zero_le _) (show (0,n) ∈ Finset.HasAntidiagonal.antidiagonal n by simp))

theorem count_cat (n : ℕ) : count n ≤ 2 ^ (n+1) * catalan n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => norm_num [count]
    | n+2 =>
      rw [count]
      have hs : (∑ i ∈ Finset.range (n+1), count (min i n) * count (n-i)) ≤
          2 ^ (n+2) * catalan (n+1) := by
        rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => catalan i * catalan j) n, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [min_eq_left (by omega : i ≤ n)]
        refine (Nat.mul_le_mul (ih i (by omega)) (ih (n-i) (by omega))).trans_eq ?_
        rw [mul_mul_mul_comm, ← pow_add, show i + 1 + (n-i+1) = n + 2 by omega]
      refine (Nat.add_le_add (ih (n+1) (by omega)) hs).trans ?_
      rw [← two_mul, ← mul_assoc, ← pow_succ']
      exact Nat.mul_le_mul_left _ (cat_step _)

theorem count_le (n : ℕ) : count n ≤ 2 * 8 ^ n := by
  refine (count_cat n).trans ?_
  have h : catalan n ≤ 4 ^ n := by
    rw [catalan_eq_centralBinom_div]
    exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n)
  refine (Nat.mul_le_mul_left _ h).trans_eq ?_
  rw [pow_succ', mul_assoc, ← mul_pow]
  norm_num

variable {A : Type*} [Ring A]

/-- Any submultiplicative weight on the ring of words is majorised
by the same count, provided the letters have the indicated weights. -/
theorem weight_k (e y h : A) (v : A → ℕ) (hz : v 0 = 0)
    (ha : ∀ a b, v (a+b) ≤ v a + v b) (hm : ∀ a b, v (a*b) ≤ v a * v b)
    (he : v e ≤ 1) (hy : v y ≤ 1) (hh : v h ≤ 2) (n : ℕ) :
    v (k e y h n) ≤ count n := by
  have sum_le (f : ℕ → A) (s : Finset ℕ) : v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [hz]
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      exact (ha _ _).trans (Nat.add_le_add_left ih _)
  have h₁ (a b : A) (hv : v a ≤ 1) : v (a*b) ≤ v b :=
    (hm _ _).trans (by simpa using Nat.mul_le_mul_right (v b) hv)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa [k, count]
    | 1 => simpa [k, count] using (h₁ y h hy).trans hh
    | n+2 =>
      rw [k, count]
      refine (ha _ _).trans (Nat.add_le_add ((h₁ _ _ hy).trans (ih _ (by omega))) ?_)
      have hee := (h₁ e e he).trans he
      refine (h₁ _ _ hee).trans ((sum_le _ _).trans (Finset.sum_le_sum ?_))
      intro i _
      exact (hm _ _).trans (Nat.mul_le_mul (ih _ (by omega)) (ih _ (by omega)))

end Bost.An.Univ
