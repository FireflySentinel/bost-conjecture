import Bost.An.Conn.Bounded

/-! # Coefficients and first derivatives for the sum of smooth layers -/
open MeasureTheory Filter
noncomputable section
namespace Bost.An.Cn.Par
open Var
variable {H : Type} [Group H] {b : ℤ → H} {v : Path}
  {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}

def cost (p : Par L f) (j : ℕ) := 16 * (jetC * p.scaleB j)^2 * p.ratio

def many (p : Par L f) (n : ℕ) (b : ℤ → H) (l m : List Axis) (v : Path) (s : ℝ) :=
  ∑ j ∈ Finset.range (p.lev n), form (p.chan j).toSmoothField (p.chan j).K (p.E n j) b
    (p.dl n (j+1)) l m v s

def SumBound (p : Par L f) (n : ℕ) := ∑ j ∈ Finset.range (p.lev n), p.cost j ≤
  p.smoothC * (n:ℝ)^(1/8:ℝ)

theorem cost_lower (p : Par L f) (j : ℕ) : (jetC * p.scaleB j)^2 ≤ p.cost j := by
  unfold cost
  nlinarith [mul_le_mul_of_nonneg_left p.ratio_ge (sq_nonneg (jetC * p.scaleB j)),
    sq_nonneg (jetC * p.scaleB j)]

theorem control_chan (p : Par L f) (j : ℕ) : Control 3 (p.scaleB j) (p.chan j).Y :=
  (p.chan j).deriv_bound

namespace Adm

theorem many_sharp (hn : p.Adm n) (hs : p.SumBound n)
    (hb : Tame b) (hv : Monotone v) (s : ℝ) (i : ℤ) :
    |p.many n b [none] [some i] v s| ≤ p.smoothC * (n:ℝ)^(1/8:ℝ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun j _ =>
    form_sharp _ _ (p.chan j).K_abs hb hv (zero_le_one.trans (p.scaleB_ge j))
      (p.control_chan j) hn j s i) hs)

theorem form_crude (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s : ℝ)
    (j : ℕ) (l m : List Axis) (hl : l.length + m.length ≤ 3) :
    |form (p.chan j).toSmoothField (p.chan j).K (p.E n j) b (p.dl n (j+1)) l m v s| ≤
      p.cost j * (n:ℝ)^3 := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn.pos
  have hi := hn.dl_pos j
  have hk := p.cost_lower j
  refine (form_bound _ _ (p.chan j).K_abs hb hv (zero_le_one.trans (p.scaleB_ge j))
    (p.control_chan j) hn j (hn.dl_pos _) s l m (by omega) (by omega)).trans ?_
  exact mul_le_mul hk ((pow_le_pow_left₀ (by positivity) (hn.inv_le j) _).trans
    (pow_le_pow_right₀ h₁ hl)) (by positivity) ((sq_nonneg _).trans hk)

theorem sum_crude (hn : p.Adm n) (hs : p.SumBound n) :
    ∑ j ∈ Finset.range (p.lev n), p.cost j * (n:ℝ)^3 ≤ p.smoothC * (n:ℝ)^4 := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn.pos
  have he : (n:ℝ)^(1/8:ℝ) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1:ℝ)/8 ≤ 1)
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left he p.smoothC_nonneg))
    (by positivity : (0:ℝ) ≤ (n:ℝ)^3)).trans (le_of_eq (by ring))

theorem many_deriv (hn : p.Adm n) (hs : p.SumBound n) (hb : Tame b) (hv : Monotone v)
    (s : ℝ) (a c e : Axis) :
    BoundD a v s (p.many n b [c] [e]) (2 * p.smoothC * (n:ℝ)^4) := by
  let G := fun j => form (p.chan j).toSmoothField (p.chan j).K (p.E n j) b (p.dl n (j+1)) [c] [e]
  have h (j : ℕ) : BoundD a v s (G j) (2 * (p.cost j * (n:ℝ)^3)) := by
    rw [two_mul]
    exact ⟨_,form_has _ _ hb (hn.E_smooth j) _ [c] [e] a v s,
      (abs_add_le _ _).trans (add_le_add (hn.form_crude hb hv s j _ _ (by simp))
        (hn.form_crude hb hv s j _ _ (by simp)))⟩
  refine (BoundD.sum (T := Finset.range (p.lev n)) (G := G) (fun j _ => h j)).mono ?_
  rw [← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hn.sum_crude hs) (by norm_num)

theorem lay_sum_bound (hn : p.Adm n) (hs : p.SumBound n) (hb : Tame b) (hv : Monotone v)
    (s : ℝ) (i : ℤ) :
    |∑ j ∈ Finset.range (p.lev n), lay (p.chan j).toSmoothField (p.chan j).K
      (p.E n j) (p.dl n (j+1)) v b s i| ≤ p.smoothC * (n:ℝ)^4 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_) (hn.sum_crude hs))
  rw [lay_eq _ _ hb (hn.E_smooth _),abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans
    (hn.form_crude hb hv s j _ _ (by simp))

end Adm
end Bost.An.Cn.Par
