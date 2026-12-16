import Bost.An.Conn.Extended

/-! # Uniform polynomial bounds and the sharper time contraction bound -/
open MeasureTheory Filter
noncomputable section
namespace Bost.An.Cn.Par
open Var
variable {H : Type} [Group H] {b : ℤ → H} {v : Var.Path}
  {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}

def C (p : Par L f) := 1 + 10*CW + 36*CW^2*CR + 2*p.smoothC + 4*p.pointC

theorem C_le (p : Par L f) :
    10*CW + p.smoothC + 2*p.pointC ≤ p.C ∧
    1 + p.smoothC + p.pointC ≤ p.C ∧
    36*CW^2*CR + 2*p.smoothC + 4*p.pointC ≤ p.C := by
  have h := p.smoothC_nonneg
  have h' := p.pointC_nonneg
  have h₁ := CW_nonneg
  have h₂ := zero_le_one.trans CR_one
  have h₃ : 0 ≤ CW^2*CR := by positivity
  unfold C
  constructor
  · linarith
  constructor <;> linarith

namespace Adm
theorem n_pows (hn : p.Adm n) :
    (n:ℝ) ≤ (n:ℝ)^(9/8:ℝ) ∧ (n:ℝ)^(9/8:ℝ) ≤ (n:ℝ)^5 ∧ (n:ℝ)^3 ≤ (n:ℝ)^5 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn.pos
  refine ⟨?_,?_,pow_le_pow_right₀ h (by decide)⟩
  · simpa using Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ) ≤ 9/8)
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)

theorem beta_bound (hn : p.Adm n) (hs : p.SumBound n) (hb : Tame b) (hv : Monotone v)
    (s : ℝ) (i : ℤ) : |hn.conn.beta v b s i| ≤ p.C * (n:ℝ)^(9/8:ℝ) := by
  have h := hn.pos
  rw [hn.extM_none hb, extM]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(9/8:ℝ))]
  have ha : |p.first n hb none i v s| ≤ 10 * CW :=
    rawB_le L _ (hn.dl_pos _) hb hv (cutSet_mem hb) s i
  have he : (n:ℝ) * (n:ℝ)^(1/8:ℝ) = (n:ℝ)^(9/8:ℝ) := by
    rw [show (9:ℝ)/8 = 1 + 1/8 by norm_num,Real.rpow_add (by positivity),Real.rpow_one]
  refine (add_le_add (add_le_add (mul_le_mul hn.n_pows.1 ha (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (hn.many_sharp hs hb hv s i) (Nat.cast_nonneg n)))
    (mul_le_mul_of_nonneg_left (hn.ptCurv_bound hb hv s _ _) (by positivity))).trans ?_
  rw [mul_left_comm (n:ℝ) p.smoothC,he]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right p.C_le.1 (by positivity))

theorem a_bound (hn : p.Adm n) (hs : p.SumBound n) (hb : Tame b) (hv : Monotone v)
    (s : ℝ) (i : ℤ) : |hn.conn.a v b s i| ≤ p.C * (n:ℝ)^5 := by
  change |p.co n v b s i| ≤ _
  rw [co,ite_eq_left hb]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(9/8:ℝ))]
  refine (add_le_add (add_le_add (mul_le_mul (hn.n_pows.1.trans hn.n_pows.2.1)
    (raw_bound L _ (hn.dl_pos _) hb hv s i) (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (hn.lay_sum_bound hs hb hv s i) (Nat.cast_nonneg n)))
    (mul_le_mul hn.n_pows.2.1 (hn.cen_bound hb hv s i) (abs_nonneg _) (by positivity))).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right p.C_le.2.1 (by positivity))

theorem extM_bound (hn : p.Adm n) (hs : p.SumBound n) (hb : Tame b) (hv : Monotone v)
    (s : ℝ) (a c : Axis) (j : ℤ) : |D a (p.extM n hb c j) v s| ≤ p.C * (n:ℝ)^5 := by
  have hh := ((hn.first_deriv hb hv s a c j).mul (Nat.cast_nonneg n : (0:ℝ) ≤ n)).add
    ((hn.many_deriv hs hb hv s a c (some j)).mul (Nat.cast_nonneg n : (0:ℝ) ≤ n))
  have h := hh.sub ((hn.ptCurv_deriv hb hv s a c (some j)).mul (by positivity : 0 ≤ (n:ℝ)^(9/8:ℝ)))
  have hr := zero_le_one.trans CR_one
  have hi := hn.dl_pos 0
  have ha : (n:ℝ) * (36 * rawD (p.dl n 0)) ≤ 36 * CW^2 * CR * (n:ℝ)^5 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn.n_pows.2.2 (by positivity))
    have he := pow_le_pow_left₀ (inv_nonneg.mpr hi.le) (hn.inv_le 0) 2
    unfold rawD
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ CW^2*CR)) (by norm_num : (0:ℝ) ≤ 36))
      (Nat.cast_nonneg n)) (le_of_eq (by ring))
  refine h.le.trans ((add_le_add (add_le_add ha le_rfl)
    (mul_le_mul_of_nonneg_right hn.n_pows.2.1 (mul_nonneg (by norm_num) p.pointC_nonneg))).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right p.C_le.2.2 (by positivity))

end Adm
end Bost.An.Cn.Par
