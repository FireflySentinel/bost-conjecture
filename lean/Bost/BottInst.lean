module

public import Definitions.BottInst

public import Bost.KDefs

@[expose] public section

noncomputable section
namespace Bost.Bott
variable {d : ℕ}

theorem den (v : Fin d → ℝ) : 0 < b v + a v ^ 2 := by
  by_cases h : v = 0
  · simp [h,a,b]
  have hp : ∃ i, v i ≠ 0 := by
    by_contra! hh
    exact h (funext hh)
  obtain ⟨i,hi⟩ := hp
  have hb : 0 < b v := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  positivity

@[fun_prop] theorem cont_a : Continuous (a (d := d)) := by unfold a; fun_prop
@[fun_prop] theorem cont_b : Continuous (b (d := d)) := by unfold b; fun_prop
@[fun_prop] theorem cont_u : Continuous (u (d := d)) :=
  (cont_b.sub (cont_a.pow 2)).div (cont_b.add (cont_a.pow 2)) (fun v => (den v).ne')
@[fun_prop] theorem cont_w : Continuous (w (d := d)) :=
  (continuous_const.mul cont_a).div (cont_b.add (cont_a.pow 2)) (fun v => (den v).ne')
@[fun_prop] theorem cont_y (i : Fin d) : Continuous fun v => y v i := cont_w.mul (continuous_apply i)

theorem circle_inv (v : Fin 1 → ℝ) : circle v * star (circle v) = 1 :=
  circleMap.property.1 v

theorem oct_norm (a : ℝ) (b : Fin 7 → ℝ) :
    oct a b * (oct a b).transpose = (a^2 + ∑ i, (b i)^2) • (1 : Matrix (Fin 8) (Fin 8) ℝ) :=
  (octMatrix a b).property

end Bost.Bott
