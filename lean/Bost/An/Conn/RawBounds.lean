import Bost.An.Conn.RowDerivative

/-! # Bounds for the raw curvature and its contraction -/
open MeasureTheory Set Filter
noncomputable section
namespace Bost.An.Cn.Var
variable {H : Type} [Group H] {b : ℤ → H} {v : Path} {T : Finset ℤ} {φ : H → ℝ}
  {d s : ℝ}

def rawD (d : ℝ) := CW^2 * CR * (d⁻¹)^2

theorem rawD_ge (hd : 0 < d) (hd' : d ≤ 1) : CW^2 ≤ rawD d ∧ CW * CR * (d⁻¹)^2 ≤ rawD d ∧
    CW ≤ rawD d ∧ d⁻¹ * CR ≤ rawD d := by
  have h : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr hd'
  have h₁ := CW_one
  have h₂ := CR_one
  have hc : CW ≤ CW^2 := by nlinarith
  have he : d⁻¹ ≤ (d⁻¹)^2 := by nlinarith
  have h₃ : CW^2 ≤ rawD d := by
    unfold rawD
    exact le_trans (le_mul_of_one_le_right (sq_nonneg _) h₂)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))
  refine ⟨h₃,?_,hc.trans h₃,?_⟩
  · unfold rawD; gcongr
  · unfold rawD
    rw [mul_comm d⁻¹]
    exact mul_le_mul (le_mul_of_one_le_left (by linarith) (h₁.trans hc)) he
      (by positivity) (by positivity)

theorem row_deriv_bound (hd : 0 < d) (hd' : d ≤ 1) (hb : Tame b) (hv : Monotone v)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (hp : ∀ x, |φ x| ≤ 1)
    (a : Axis) (s : ℝ) (i : ℤ) :
    BoundD a v s (fun v s => row d T b φ (fun w => psi (w-s)) v i) (26 * rawD d) := by
  let c := fun m => φ (b m)-φ (b (m+1))
  let A := fun m => slope a m * (deriv psi (v m-s) * Us d ((m-i).sign : ℝ) (v m-v i) * c m)
  let B := fun m => (slope a m-slope a i) * (psi (v m-s) * rhoD d (v i,v m) * c m)
  have h (m : ℤ) : Has a (fun v s => piece d i m v s * c m) v s (-A m + 2*B m) := by
    have he := HasDerivAt.mul_const (piece_has a i m v s d) (c m)
    refine he.congr_deriv ?_
    unfold A B win
    ring
  refine ⟨_,Has.sum (S := T) (f := fun m v s => piece d i m v s * c m) (fun m _ => h m),?_⟩
  have hA : |∑ m ∈ T, A m| ≤ 10*CW := signed_row hd hb hv hT hp (window_deriv s) a i
  have hB : |∑ m ∈ T, B m| ≤ 4*(2*CW*CR*(d⁻¹)^2) :=
    signed_jumps hb hv hT hp (window_rho hd hd' s (v i)) a i
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hA,hB,(rawD_ge hd hd').2.1,(rawD_ge hd hd').2.2.1]

theorem win_mul_deriv {g : Field} {a : Axis} {i : ℤ}
    (hd : 0 < d) (hd' : d ≤ 1) (hg : |g v s| ≤ 10 * CW)
    (hh : BoundD a v s g (26 * rawD d)) :
    BoundD a v s (fun v s => win i v s * g v s) (36*rawD d) := by
  obtain ⟨y,hy,hb⟩ := hh
  refine ⟨_,(win_has a i v s).mul hy,(abs_add_le _ _).trans ?_⟩
  rw [abs_mul,abs_mul,abs_neg,abs_mul]
  refine (add_le_add (mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (slope_abs _ _)).trans
    (CW_deriv _)) hg (abs_nonneg _) CW_nonneg)
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_psi_le _)).trans hb)).trans ?_
  linarith only [(rawD_ge hd hd').1]

omit [Group H] in
theorem piece_bounds (hd : 0 < d) (hd' : d ≤ 1) (hp : ∀ x, |φ x| ≤ 1)
    (a : Axis) (s : ℝ) (i m : ℤ) :
    let g := fun v s => piece d i m v s * (φ (b m)-φ (b (m+1)))
    |g v s| ≤ 10*CW ∧ BoundD a v s g (26*rawD d) := by
  intro g
  have h₁ := CW_one
  have h₂ := (rawD_ge hd hd').2.2.1
  have he : |Us d ((m-i).sign : ℝ) (v m-v i)| ≤ 2 := Us_abs d (sigma_abs _ _) _
  constructor
  · unfold g piece win
    rw [abs_mul,abs_mul]
    exact (mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (abs_psi_le _)).trans he)
      (diff_abs hp _ _) (abs_nonneg _) (by norm_num)).trans (by linarith)
  · refine ⟨_,HasDerivAt.mul_const (piece_has a i m v s d) (φ (b m)-φ (b (m+1))),?_⟩
    rw [abs_mul]
    refine (mul_le_mul (abs_add_le _ _) (diff_abs hp _ _) (abs_nonneg _) (by positivity)).trans ?_
    simp only [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hw := CW_nonneg
    have hr := (rhoD_abs hd (v i) (v m)).trans (rawD_ge hd hd').2.2.2
    have ha := (abs_sub (slope a m) (slope a i)).trans (add_le_add (slope_abs _ _) (slope_abs _ _))
    have hb' : |win m v s| ≤ 1 := abs_psi_le _
    have h₀ := hw.trans h₂
    have hh := mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (slope_abs a m)).trans
      (CW_deriv (v m-s))) he (abs_nonneg _) hw
    have ht := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))
      hr (abs_nonneg _) (by norm_num)
    have ht' := (mul_le_of_le_one_left (by positivity : 0 ≤ 2 * |slope a m - slope a i| *
      |rhoD d (v i,v m)|) hb').trans ht
    linarith only [hh,ht',h₂,h₀]

end Bost.An.Cn.Var
