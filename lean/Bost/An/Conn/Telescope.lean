module

public import Bost.An.Conn.Gain
public import Bost.An.Conn.Penalty
public import Bost.An.Conn.Parameters

@[expose] public section

open MeasureTheory
noncomputable section
namespace Bost.An.Cn
variable {H : Type*} [Group H] {L : WordLen H} {b : ℤ → H} {v : ℤ → ℝ}
  {f : Fix} {p : Par L f} {n : ℕ}

def Fix.acc (f : Fix) (j : ℕ) := 60 * f.εs * (1 - 1/(1+j : ℝ))

theorem Fix.acc_step (j : ℕ) : f.acc j + 30 * f.eps j ≤ f.acc (j+1) := by
  have he := f.εs_pos
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  unfold acc eps
  push_cast
  field_simp
  nlinarith [mul_nonneg he.le hj]

theorem Fix.acc_le (j : ℕ) : f.acc j ≤ 60 * f.εs :=
  mul_le_of_le_one_right (by have := f.εs_pos; positivity) (sub_le_self _ (by positivity))

namespace Par
def pot (p : Par L f) (n : ℕ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (j : ℕ) :=
  wint (potential L (rad p.R f.J j) (p.E n j) v b s)

def total (p : Par L f) (n : ℕ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (j : ℕ) :=
  (∑ᶠ i, raw L p.R (p.dl n 0) v b s i) +
    ∑ k ∈ Finset.range j, work (p.chan k).toSmoothField (p.chan k).K (p.E n k)
      (p.dl n (k+1)) v b s

theorem rad_pos_all (p : Par L f) (j : ℕ) : (0:ℝ) < rad p.R f.J j := by
  have hR : 0 < p.R := by have := p.R_ge; omega
  unfold rad
  positivity

namespace Adm
theorem last_loss (hn : p.Adm n) (hb : Tame b) (v : ℤ → ℝ) (s : ℝ) :
    p.loss n v b s = wint (fun _ => 1/5) - p.pot n v b s (p.lev n) := by
  have h : rad p.R f.J (p.lev n) = rad p.R f.J f.J := by
    simp [rad,min_eq_right hn.J_le_lev]
  unfold pot wint
  rw [h, ← integral_sub (win_int continuous_const)
    (win_int (potential_cont (p.rad_pos_all f.J) (hn.E_smooth _) hb v s))]
  simp only [loss,qq,tP,hb,ite_true,add_sub_cancel_right,potential,phi,mul_sub]

theorem total_lower (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s : ℝ)
    (hr : wint (fun _ => 1/5) - p.pot n v b s 0 - 152 * CW ^ 2 * p.dl n 0 ^ 2 ≤
      ∑ᶠ i, raw L p.R (p.dl n 0) v b s i) {j : ℕ} (hj : j ≤ p.lev n) :
    wint (fun _ => 1/5) - p.pot n v b s j - f.acc j - 304 * CW ^ 2 * p.dl n j ^ 2 ≤
      p.total n v b s j := by
  induction j with
  | zero =>
    simp only [total, Finset.range_zero, Finset.sum_empty, add_zero,Fix.acc, Nat.cast_zero,
      div_one,sub_self,mul_zero,sub_zero]
    linarith [mul_nonneg (sq_nonneg CW) (sq_nonneg (p.dl n 0))]
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    have h₁ := ih hj'
    have h₂ := smooth_gain (p.chan j) (p.rad_pos_all j) (p.rad_pos_all (j+1)) (f.eps_pos j).le
      (hn.dl_pos (j+1)) (by linarith [hn.dl_le hj, f.δs_le]) (hn.E_dist hj') (hn.E_smooth j) hb hv s
    have hs : 2 * p.dl n j ^ 2 ≤ p.dl n (j+1) ^ 2 := by
      nlinarith [hn.dl_step j,hn.dl_pos j,hn.dl_pos (j+1)]
    have he : p.E n (j+1) = cv (p.dl n (j+1)) (p.E n j) := cdf_succ _ _
    rw [← he] at h₂
    unfold total pot at *
    rw [Finset.sum_range_succ]
    linarith only [h₁,h₂,f.acc_step j,mul_le_mul_of_nonneg_left hs (sq_nonneg CW)]

theorem work_of_raw (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s : ℝ)
    (hr : wint (fun _ => 1/5) - p.pot n v b s 0 - 152 * CW ^ 2 * p.dl n 0 ^ 2 ≤
      ∑ᶠ i, raw L p.R (p.dl n 0) v b s i) :
    p.loss n v b s - (60 * f.εs + 304 * CW ^ 2 * f.δs ^ 2) ≤ p.lagWork n v b s := by
  have h := hn.total_lower hb hv s hr le_rfl
  have hh := pow_le_pow_left₀ (hn.dl_pos _).le (hn.dl_le le_rfl) 2
  rw [hn.last_loss hb]
  change _ ≤ p.total n v b s (p.lev n)
  linarith only [h,f.acc_le (p.lev n),mul_le_mul_of_nonneg_left hh (sq_nonneg CW)]

end Adm
end Par
end Bost.An.Cn
