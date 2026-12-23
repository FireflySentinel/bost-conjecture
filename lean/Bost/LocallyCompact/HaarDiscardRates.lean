module

public import Bost.LocallyCompact.HaarRowRate

@[expose] public section

noncomputable section
open Filter

namespace Bost.LocallyCompact.HaarWords

private theorem eventually_linear_le_quadratic (A B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, A*(n:ℝ)+B ≤ c*(n:ℝ)^2 := by
  have h₀ : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h₀.eventually (eventually_ge_atTop ((|A|+|B|)/c)),eventually_ge_atTop 1] with n hn h₁
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast h₁
  have h := (div_le_iff₀ hc).mp hn
  have hi := mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ) by positivity)
  have hA := mul_le_mul_of_nonneg_right (le_abs_self A) (show 0 ≤ (n:ℝ) by positivity)
  have hB := mul_le_mul_of_nonneg_left hn₁ (abs_nonneg B)
  nlinarith [le_abs_self B]

theorem eventually_discardedRowBound {a b d γ : ℝ} (hab : b < a) (hd : 0 ≤ d)
    (U : ℕ → ℝ)
    (hU : ∀ᶠ n : ℕ in atTop, U n ≤ Real.exp (γ*n)) :
    ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      U n*(2*(1/2:ℝ)^(n^2))+
        (Real.exp ((b-a)*(n:ℝ)^2)*U n)*(Real.exp (2*d*n)+2) ≤ Real.exp (-c*(n:ℝ)^2) := by
  let e := min (Real.log 2) (a-b)
  have he : 0 < e := lt_min (Real.log_pos (by norm_num)) (sub_pos.mpr hab)
  let c := e/2
  have hc : 0 < c := by positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [hU,eventually_linear_le_quadratic γ (2*Real.log 2) hc,
    eventually_linear_le_quadratic (γ+2*d) (Real.log 6) hc] with n hUn hN₁ hN₂
  let x := (n:ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hE : 1 ≤ Real.exp (2*d*x) := Real.one_le_exp (by positivity)
  have hpower : (1/2:ℝ)^(n^2) = Real.exp (-(Real.log 2)*x^2) := by
    rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num,
      ← Real.exp_nat_mul]
    congr 1
    push_cast
    dsimp only [x]
    ring
  have h₁ : U n*(2*(1/2:ℝ)^(n^2)) ≤ (1/2:ℝ)*Real.exp (-c*x^2) := by
    rw [hpower]
    have he₁ : e ≤ Real.log 2 := min_le_left _ _
    have hE₁ : γ*x+2*Real.log 2-Real.log 2*x^2 ≤ -c*x^2 := by
      have h := mul_le_mul_of_nonneg_right he₁ (sq_nonneg x)
      change γ*x+2*Real.log 2 ≤ c*x^2 at hN₁
      dsimp only [c] at hN₁ ⊢
      nlinarith
    have h := Real.exp_le_exp.mpr hE₁
    rw [show γ*x+2*Real.log 2-Real.log 2*x^2 =
      γ*x+(Real.log 2+Real.log 2)+(-(Real.log 2)*x^2) by ring,
      Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),← pow_two] at h
    calc
      _ ≤ Real.exp (γ*x)*(2*Real.exp (-(Real.log 2)*x^2)) :=
        mul_le_mul_of_nonneg_right hUn (by positivity)
      _ = (1/2:ℝ)*((Real.exp (γ*x)*2^2)*Real.exp (-(Real.log 2)*x^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
  have h₂ : (Real.exp ((b-a)*x^2)*U n)*(Real.exp (2*d*x)+2) ≤ (1/2:ℝ)*Real.exp (-c*x^2) := by
    have he₂ : e ≤ a-b := min_le_right _ _
    have hE₂ : (γ+2*d)*x+Real.log 6+(b-a)*x^2 ≤ -c*x^2 := by
      have h := mul_le_mul_of_nonneg_right he₂ (sq_nonneg x)
      change (γ+2*d)*x+Real.log 6 ≤ c*x^2 at hN₂
      dsimp only [c] at hN₂ ⊢
      nlinarith
    have h := Real.exp_le_exp.mpr hE₂
    rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<6),add_mul,Real.exp_add] at h
    calc
      _ ≤ (Real.exp ((b-a)*x^2)*Real.exp (γ*x))*(3*Real.exp (2*d*x)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hUn (Real.exp_nonneg _)) ?_ (by positivity) (by positivity)
        linarith
      _ = (1/2:ℝ)*((Real.exp (γ*x)*Real.exp (2*d*x)*6)*Real.exp ((b-a)*x^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Bost.LocallyCompact.HaarWords
