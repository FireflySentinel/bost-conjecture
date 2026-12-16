import Bost.An.Conn.Sharp

/-! # Summing polynomial losses over the smoothing scales -/
open MeasureTheory Filter
noncomputable section
namespace Bost.An.Cn.Par
variable {H : Type} [Group H] {L : WordLen H} {f : Fix} (p : Par L f) {n : ℕ}
open Var

theorem lev_tendsto : Tendsto p.lev atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [eventually_ge_atTop j, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (bs p.R f.J j / f.δs))] with n hj he
  exact Nat.le_findGreatest hj (by rw [mul_comm]; exact (div_le_iff₀ f.δs_pos).mp he)

theorem bs_exp (j : ℕ) : (2:ℝ)^(j+1) ≤ bs p.R f.J j := by
  induction j with
  | zero => norm_num; linarith [(p.bs_step 0).1]
  | succ j ih => rw [pow_succ]; linarith [(p.bs_step j).2]

theorem lev_pow (k : ℕ) : ∀ᶠ n : ℕ in atTop, (1 + (p.lev n : ℝ))^k ≤ (n:ℝ)^(1/8 : ℝ) := by
  have he := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (k*8)
    (by norm_num : (1:ℝ) < 2)).bound (by norm_num : (0:ℝ) < 1)
  have ht : Tendsto (fun n => p.lev n + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ (p.lev i)) p.lev_tendsto
  filter_upwards [ht.eventually he,p.adm_eventually] with n hh hn
  simp only [Real.norm_eq_abs,one_mul,abs_of_nonneg (by positivity : 0 ≤ ((p.lev n + 1 : ℕ) : ℝ)^(k*8)),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(p.lev n+1))] at hh
  have hs : ((1 + (p.lev n : ℝ))^k)^8 ≤ (n:ℝ) := by
    rw [← pow_mul,add_comm,← Nat.cast_succ]
    exact hh.trans ((p.bs_exp _).trans (hn.lev_le.trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
      (by linarith [f.δs_le]))))
  have h := Real.rpow_le_rpow (by positivity) hs (by norm_num : (0:ℝ) ≤ 1/8)
  rw [← Real.rpow_natCast_mul (by positivity)] at h
  norm_num at h
  exact h

def scaleB (j : ℕ) := p.B * (1+j)^p.e

theorem scaleB_ge (j : ℕ) : 1 ≤ p.scaleB j := one_le_mul_of_one_le_of_one_le
  p.B_ge (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))

def smoothC : ℝ := 16 * (jetC * p.B)^2 * p.ratio

theorem smoothC_nonneg : 0 ≤ p.smoothC :=
  mul_nonneg (by positivity) (le_trans (by norm_num) p.ratio_ge)

theorem scale_sum : ∀ᶠ n : ℕ in atTop, ∑ j ∈ Finset.range (p.lev n), 16 * (jetC * p.scaleB j)^2 * p.ratio ≤
    p.smoothC * (n:ℝ)^(1/8:ℝ) := by
  filter_upwards [p.lev_pow (p.e*2+1)] with n hn
  have he (j : ℕ) : 16 * (jetC * p.scaleB j)^2 * p.ratio = p.smoothC * (1+j)^(p.e*2) := by
    unfold scaleB smoothC
    rw [pow_mul]; ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ p.smoothC_nonneg
  refine le_trans ?_ hn
  rw [pow_succ,mul_comm ((1 + (p.lev n : ℝ))^(p.e*2))]
  have h (j : ℕ) (hj : j ∈ Finset.range (p.lev n)) : (1+j : ℝ)^(p.e*2) ≤ (1 + (p.lev n:ℝ))^(p.e*2) :=
    pow_le_pow_left₀ (by positivity) (by gcongr; exact (Finset.mem_range.mp hj).le) _
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  gcongr
  linarith

variable {p}

theorem Adm.inv_le (_hn : p.Adm n) (j : ℕ) : (p.dl n j)⁻¹ ≤ n := by
  rw [dl,inv_div]
  exact div_le_self (Nat.cast_nonneg _) (le_trans (by norm_num) (p.bs_step _).1)

theorem Adm.inv_ge (hn : p.Adm n) {j : ℕ} (hj : j ≤ p.lev n) : 1 ≤ (p.dl n j)⁻¹ :=
  one_le_inv₀ (hn.dl_pos _ ) |>.mpr (by linarith [hn.dl_le hj,f.δs_le])

theorem Adm.inv_last (hn : p.Adm n) : (p.dl n (p.lev n))⁻¹ ≤ (f.δs/2)⁻¹ :=
  (inv_le_inv₀ (hn.dl_pos _) (half_pos f.δs_pos)).mpr hn.dl_last.le

end Bost.An.Cn.Par
