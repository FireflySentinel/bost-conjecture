module

public import Bost.An.Grass

@[expose] public section

noncomputable section

namespace Bost.LocallyCompact
open Bost.An Gr

def singleTerminalTerms (d : ℤ → ℝ) : List (ℤ → ℝ) → List (Gr ℝ)
  | [] => []
  | a::L => (oneForm d*(L.map oneForm).prod) ::
      (singleTerminalTerms d L).map (fun t => oneForm a*t)

@[simp] theorem length_singleTerminalTerms (d : ℤ → ℝ) (L : List (ℤ → ℝ)) :
    (singleTerminalTerms d L).length = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [singleTerminalTerms,ih]

private theorem form_square_zero (d : ℤ → ℝ) : oneForm d*oneForm d = 0 := by
  rw [oneForm_mul_oneForm]
  rw [show (fun i j => d i*d j-d j*d i) = fun _ _ => (0:ℝ) from
    funext fun i => funext fun j => sub_eq_zero.mpr (mul_comm _ _),twoForm_zero]

private theorem form_anticommute (d a : ℤ → ℝ) :
    oneForm d*oneForm a = -(oneForm a*oneForm d) := by
  have h := odd_mul (f := oneForm d) (fun _ _ => mul_comm _ _) (bar_oneForm d) (oneForm a)
  simpa only [bar_oneForm,neg_mul] using h

private theorem list_sum_left_mul (r : Gr ℝ) (L : List (Gr ℝ)) :
    (L.map (r * ·)).sum = r * L.sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih,mul_add]

private theorem terminal_mul_singleTerminalTerms (d : ℤ → ℝ) (L : List (ℤ → ℝ)) :
    oneForm d*(singleTerminalTerms d L).sum = 0 := by
  induction L with
  | nil => simp [singleTerminalTerms]
  | cons a L ih =>
    simp only [singleTerminalTerms,List.sum_cons,list_sum_left_mul,mul_add,← mul_assoc]
    rw [form_square_zero,zero_mul,zero_add,form_anticommute,neg_mul,mul_assoc,ih,mul_zero,neg_zero]

theorem prod_moving_cut_pullback (d : ℤ → ℝ) (L : List (ℤ → ℝ)) :
    (L.map (fun a => oneForm (fun i => a i-d i))).prod =
      (L.map oneForm).prod - (singleTerminalTerms d L).sum := by
  induction L with
  | nil => simp [singleTerminalTerms]
  | cons a L ih =>
    simp only [oneForm_sub] at ih
    simp only [List.map_cons,List.prod_cons,oneForm_sub,singleTerminalTerms,List.sum_cons,
      list_sum_left_mul]
    rw [ih,sub_mul,mul_sub,mul_sub,terminal_mul_singleTerminalTerms,sub_zero]
    abel

theorem cut_degree_weight (z : ℝ) (hz : z ≠ 0) (old appended col : ℕ)
    (h : col ≤ old+appended) :
    z^(old+appended-col) * z^((col:ℤ)-(old:ℤ)) = z^appended := by
  rw [← zpow_natCast, ← zpow_add₀ hz]
  have he : (↑(old+appended-col) : ℤ) + ((col:ℤ)-(old:ℤ)) = (appended:ℤ) := by omega
  rw [he,zpow_natCast]

end Bost.LocallyCompact
