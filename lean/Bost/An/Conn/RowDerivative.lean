import Bost.An.Conn.VariationNorm

/-! # Directional derivatives of translated one-sided kernels -/
open MeasureTheory Set Filter
noncomputable section
namespace Bost.An.Cn.Var
variable {H : Type} [Group H] {b : ℤ → H} {v : Path} {T : Finset ℤ} {φ : H → ℝ}
  {d s C : ℝ} {g : ℝ → ℝ}

theorem slope_abs (a : Axis) (i : ℤ) : |slope a i| ≤ 1 := by
  cases a with
  | none => simp [slope]
  | some k => by_cases h : i = k <;> simp [slope,h]

theorem slope_sum (a : Axis) {R : ℤ → ℝ} (h : ∀ i, |R i| ≤ C)
    (hs : |∑ m ∈ T, R m| ≤ C) : |∑ m ∈ T, slope a m * R m| ≤ C := by
  cases a with
  | none => simpa only [slope,one_mul] using hs
  | some k =>
    by_cases hk : k ∈ T
    · rw [Finset.sum_eq_single_of_mem k hk (fun i _ hi => by simp [slope,hi])]
      simpa [slope] using h k
    · rw [Finset.sum_eq_zero (fun i hi => by simp [slope,show i ≠ k by rintro rfl; contradiction]),abs_zero]
      exact (abs_nonneg _).trans hs

theorem sigma_abs (m i : ℤ) : |((m-i).sign : ℝ)| ≤ 1 := by
  rcases lt_trichotomy m i with h|h|h
  · rw [Int.sign_eq_neg_one_of_neg (by omega)]; norm_num
  · subst m; simp
  · rw [Int.sign_eq_one_of_pos (by omega)]; norm_num

omit [Group H] in
theorem diff_abs (hp : ∀ x, |φ x| ≤ 1) (x y : H) : |φ x-φ y| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (hp x) (hp y)).trans (by norm_num))

theorem signed_row (hd : 0 < d) (hb : Tame b) (hv : Monotone v)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (hp : ∀ x, |φ x| ≤ 1)
    (hg : Window s C g) (a : Axis) (i : ℤ) :
    |∑ m ∈ T, slope a m * (g (v m) * Us d ((m-i).sign : ℝ) (v m-v i) *
      (φ (b m)-φ (b (m+1))))| ≤ 10*C := by
  have hc := (abs_nonneg _).trans (hg.val 0)
  refine slope_sum a (fun m => ?_) (row_bound hd hb hv hT hp hg i)
  rw [abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul (hg.val _) (Us_abs d (sigma_abs m i) _) (abs_nonneg _) hc)
    (diff_abs hp _ _) (abs_nonneg _) (by positivity)).trans (by linarith)

theorem signed_jumps (hb : Tame b) (hv : Monotone v) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T)
    (hp : ∀ x, |φ x| ≤ 1) (hg : Window s C g) (a : Axis) (i : ℤ) :
    |∑ m ∈ T, (slope a m-slope a i) * (g (v m) * (φ (b m)-φ (b (m+1))))| ≤ 4*C := by
  have hc := (abs_nonneg _).trans (hg.val 0)
  have he : |jumps T b φ g v| ≤ 2*C :=
    (jumps_bound hb hv hT hp hg.smooth hg.compact).trans (by linarith [hg.variation])
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  refine (abs_sub _ _).trans ((add_le_add (slope_sum a ?_ he) ?_).trans
    (by linarith : 2*C + 2*C ≤ 4*C))
  · intro m
    rw [abs_mul]
    exact (mul_le_mul (hg.val _) (diff_abs hp _ _) (abs_nonneg _) hc).trans (by linarith)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (slope_abs _ _)).trans he

def win (i : ℤ) (v : Path) (s : ℝ) := psi (v i-s)
def piece (d : ℝ) (i m : ℤ) (v : Path) (s : ℝ) :=
  win m v s * Us d ((m-i).sign : ℝ) (v m-v i)

theorem win_has (a : Axis) (i : ℤ) (v : Path) (s : ℝ) :
    Has a (win i) v s (-(slope a i) * deriv psi (v i-s)) := by
  have h := (slope_deriv a v s i (base a v s)).neg
  simp only [Pi.neg_def,neg_sub] at h
  have he := ((psi_diff _).hasDerivAt.comp (base a v s) h)
  simp only [U_base,V_base] at he
  rw [mul_comm]
  exact he

theorem piece_has (a : Axis) (i m : ℤ) (v : Path) (s d : ℝ) :
    Has a (piece d i m) v s
      (-slope a m * deriv psi (v m-s) * Us d ((m-i).sign : ℝ) (v m-v i) +
        win m v s * (2 * (slope a m-slope a i) * rhoD d (v i,v m))) := by
  have h := (slope_deriv a v s i (base a v s)).sub (slope_deriv a v s m (base a v s))
  simp only [Pi.sub_def,sub_sub_sub_cancel_left] at h
  apply (win_has a m v s).mul (f := fun v _ => Us d ((m-i).sign : ℝ) (v m-v i))
  have he := (Us_hasDerivAt d ((m-i).sign : ℝ) _).comp (base a v s) h
  simp only [V_base] at he
  refine he.congr_deriv ?_
  unfold rhoD
  dsimp only
  ring

end Bost.An.Cn.Var
