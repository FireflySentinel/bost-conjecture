import Bost.An.Conn.Growth

/-! # Decay of the energy of the rescaled columns -/
open Filter
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {L : WordLen H} {f : Fix} (p : Par L f)

theorem Par.bs_early {j : ℕ} (hj : j ≤ f.J) :
    bs p.R f.J j = (p.R:ℝ)^((3/2:ℝ)^j) := by
  induction j with
  | zero => simp [bs]
  | succ j ih =>
    rw [bs,ite_eq_left (show j < f.J from hj),ih (by omega),← Real.rpow_mul (by positivity),pow_succ]

theorem Par.bs_late {j : ℕ} (hj : f.J ≤ j) :
    (p.R:ℝ)^(200:ℝ) ≤ bs p.R f.J j := by
  have hr : (1:ℝ) ≤ p.R := by exact_mod_cast (show 1 ≤ p.R by have := p.R_ge; omega)
  have hm : Monotone (bs p.R f.J) := monotone_nat_of_le_succ
    (fun i => by linarith [(p.bs_step i).1,(p.bs_step i).2])
  refine (Real.rpow_le_rpow_of_exponent_le hr f.J_big.le).trans ?_
  rw [← p.bs_early le_rfl]
  exact hm hj

theorem Par.bs_ratio (j : ℕ) :
    √(bs p.R f.J (j+1)) / bs p.R f.J j ≤ (bs p.R f.J j)^(-(1/4):ℝ) := by
  have h := (p.bs_step j).1
  have h' : 0 < bs p.R f.J j := by linarith
  have he : bs p.R f.J (j+1) ≤ (bs p.R f.J j)^(3/2:ℝ) := by
    rw [bs]; split
    · exact le_rfl
    · rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add h',Real.rpow_one,← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by linarith)) h'.le
  apply (div_le_iff₀ h').mpr
  refine (Real.sqrt_le_sqrt he).trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul h'.le,show (3/2:ℝ)*(1/2) = -(1/4)+1 by norm_num,
    Real.rpow_add h',Real.rpow_one]

def decay (j : ℕ) : ℝ := (1+j:ℝ)^41 * ((2:ℝ)^(-(1/8):ℝ))^(j+1)

theorem decay_sum : Summable decay := by
  have h : ‖(2:ℝ)^(-(1/8):ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
      (by norm_num : -(1/8:ℝ) < 0)
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 41 h).comp_injective
    (show Function.Injective (fun i : ℕ => i+1) from Nat.succ_injective)
  unfold decay
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)] using hs

def Fix.colC (f : Fix) := (f.C₀ * (6:ℝ)^(f.J*10) * f.εs⁻¹^10)^2

theorem Par.fisher_decay (j : ℕ) :
    (1+j:ℝ) * (f.ach p.R j)^2 * (√(bs p.R f.J (j+1)) / bs p.R f.J j) ≤
      f.colC * (p.R:ℝ)^(-(1/8):ℝ) * decay j := by
  have hr : (1:ℝ) ≤ p.R := by exact_mod_cast (show 1 ≤ p.R by have := p.R_ge; omega)
  have hb : 0 < bs p.R f.J j := by linarith [(p.bs_step j).1]
  have he : (bs p.R f.J j)^(-(1/8):ℝ) ≤ ((2:ℝ)^(-(1/8):ℝ))^(j+1) := by
    rw [← Real.rpow_mul_natCast (by norm_num),mul_comm,Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (p.bs_exp j) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (p.bs_ratio j) (by positivity)).trans ?_
  rw [show -(1/4:ℝ) = -(1/8)+ -(1/8) by norm_num,Real.rpow_add hb,← mul_assoc,decay,← mul_assoc]
  apply mul_le_mul _ he (by positivity) (by unfold Fix.colC; positivity)
  rw [Fix.ach,Fix.eps,inv_div,div_eq_mul_inv,Fix.colC,pow_mul]
  split
  · have h : (p.R:ℝ) ≤ bs p.R f.J j := by
      have hm : Monotone (bs p.R f.J) := monotone_nat_of_le_succ
        (fun i => by linarith [(p.bs_step i).1,(p.bs_step i).2])
      exact hm (Nat.zero_le j)
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < (p.R:ℝ)) h (by norm_num : -(1/8:ℝ) ≤ 0))
      (by positivity : 0 ≤ (1+j:ℝ) * (f.C₀ * ((1+j:ℝ)^2 * f.εs⁻¹)^10)^2)).trans ?_
    have h6 : 1 ≤ ((6:ℝ)^f.J)^10 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one h6 2)
      (by positivity : 0 ≤ f.C₀^2*(f.εs⁻¹)^20*(p.R:ℝ)^(-(1/8):ℝ)*(1+j:ℝ)^41)
    convert hh using 1 <;> ring
  · rename_i hj
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < p.R) (200:ℝ))
      (p.bs_late (not_lt.mp hj)) (by norm_num : -(1/8:ℝ) ≤ 0)
    rw [← Real.rpow_mul (by positivity)] at h
    have ht := h.trans (Real.rpow_le_rpow_of_exponent_le hr
      (by norm_num : (200:ℝ)* -(1/8) ≤ -(1/8)-20))
    rw [Real.rpow_sub (by linarith : (0:ℝ) < p.R),Real.rpow_ofNat] at ht
    rw [rad,min_eq_right (not_lt.mp hj)]
    push_cast
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (1+j:ℝ) *
      (f.C₀*((6:ℝ)^f.J*p.R)^10*((1+j:ℝ)^2*f.εs⁻¹)^10)^2)).trans (le_of_eq ?_)
    have hr' : 0 < (p.R:ℝ) := by linarith
    field_simp

end Bost.An.Cn
