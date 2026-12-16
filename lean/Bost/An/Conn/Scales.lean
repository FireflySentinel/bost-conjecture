import Bost.An.Conn.Path

/-! # Time scales and terminal averaging window -/
open scoped ContDiff
open Filter
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {L : WordLen H} {f : Fix}
namespace Par
variable (p : Par L f) {n : ℕ}

theorem bs_step (j : ℕ) : 4 ≤ bs p.R f.J j ∧ 2 * bs p.R f.J j ≤ bs p.R f.J (j+1) := by
  have step (k : ℕ) (hk : 4 ≤ bs p.R f.J k) :
      2 * bs p.R f.J k ≤ bs p.R f.J (k+1) := by
    rw [bs]
    split
    · have h' : 2 ≤ Real.sqrt (bs p.R f.J k) := Real.le_sqrt_of_sq_le (by linarith)
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (by linarith),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_right h' (by linarith)
    · exact le_rfl
  have bound (k : ℕ) : 4 ≤ bs p.R f.J k := by
    induction k with
    | zero => rw [bs]; exact_mod_cast p.R_ge
    | succ k ih => linarith [step k ih]
  exact ⟨bound j, step j (bound j)⟩

theorem bs_large (j : ℕ) : (j : ℝ) + 1 ≤ bs p.R f.J j := by
  induction j with
  | zero => rw [Nat.cast_zero]; linarith [(p.bs_step 0).1]
  | succ j ih => push_cast; linarith [(p.bs_step j).1, (p.bs_step j).2]

theorem adm_eventually : ∀ᶠ n : ℕ in atTop, p.Adm n := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (bs p.R f.J f.J / f.δs))] with n hn he
  exact ⟨hn, by rw [mul_comm]; exact (div_le_iff₀ f.δs_pos).mp he⟩

variable {p}
namespace Adm
theorem J_le (h : p.Adm n) : f.J ≤ n := by
  have h' : (f.J : ℝ) ≤ n := by
    nlinarith [p.bs_large f.J, h.scale, f.δs_le]
  exact_mod_cast h'

theorem J_le_lev (h : p.Adm n) : f.J ≤ p.lev n :=
  Nat.le_findGreatest h.J_le h.scale

theorem lev_le (h : p.Adm n) : bs p.R f.J (p.lev n) ≤ f.δs * n :=
  Nat.findGreatest_spec (P := fun j => bs p.R f.J j ≤ f.δs * n) h.J_le h.scale

theorem lev_lt (h : p.Adm n) : p.lev n < n := by
  have h' : (p.lev n : ℝ) < n := by
    nlinarith [p.bs_large (p.lev n), h.lev_le, f.δs_le]
  exact_mod_cast h'

theorem dl_pos (h : p.Adm n) (j : ℕ) : 0 < p.dl n j :=
  div_pos (by linarith [(p.bs_step j).1]) (by exact_mod_cast h.pos)

theorem dl_step (_h : p.Adm n) (j : ℕ) : 2 * p.dl n j ≤ p.dl n (j+1) := by
  unfold dl
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (p.bs_step j).2 (by positivity)

theorem dl_mono (h : p.Adm n) : Monotone (p.dl n) :=
  monotone_nat_of_le_succ fun j => by linarith [h.dl_pos j, h.dl_step j]

theorem dl_le (h : p.Adm n) {j : ℕ} (hj : j ≤ p.lev n) : p.dl n j ≤ f.δs :=
  (h.dl_mono hj).trans ((div_le_iff₀ (by exact_mod_cast h.pos : (0 : ℝ) < n)).2 h.lev_le)

theorem dl_last (h : p.Adm n) : f.δs / 2 < p.dl n (p.lev n) := by
  have h' : f.δs * n < bs p.R f.J (p.lev n + 1) :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun j => bs p.R f.J j ≤ f.δs * n)
      (Nat.lt_succ_self _) h.lev_lt)
  rw [bs, ite_eq_right (not_lt.mpr h.J_le_lev)] at h'
  rw [dl, lt_div_iff₀ (by exact_mod_cast h.pos : (0 : ℝ) < n)]
  linarith

theorem E_smooth (h : p.Adm n) (j : ℕ) : ContDiff ℝ ∞ (p.E n j) :=
  cdf_smooth h.dl_pos j

theorem E_dist (h : p.Adm n) {j : ℕ} (hj : j ≤ p.lev n) : Dist (p.E n j) (1 / 50) :=
  (cdf_dist h.dl_pos h.dl_step j).weaken (by linarith [h.dl_le hj, f.δs_le])

end Adm
end Par
end Bost.An.Cn
