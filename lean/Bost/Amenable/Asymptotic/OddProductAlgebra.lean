module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace Bost.Asymptotic

structure OddProductIdentities {Q : Type*} [Ring Q] (a b x t y z ss sr cs cr m n : Q) : Prop where
  outer_central (w : Q) : Commute cs w
  inner_central (w : Q) : Commute cr w
  outer_sine_central (w : Q) : Commute ss w
  inner_sine_central (w : Q) : Commute sr w
  weights : Commute a b
  weight_square : a * a + b * b = 1
  left_first : Commute a x
  left_second : Commute a t
  left_third : Commute a y
  left_fourth : Commute a z
  right_first : Commute b x
  right_second : Commute b t
  right_third : Commute b y
  right_fourth : Commute b z
  square_first : a * (x * x) = a * (cs * cs)
  square_second : b * (t * t) = b * (cr * cr)
  annihilated : b * (x * t) = b * (t * x)
  outer_circle : cs * cs + ss * ss = 1
  inner_circle : cr * cr + sr * sr = 1
  anticommutator_first : x * y + y * x = 2 * (cs * cs * m)
  anticommutator_second : t * z + z * t = 2 * (cs * cr * n)
  commutator_first : x * z = z * x
  commutator_second : t * y - y * t = (t * x - x * t) * m

namespace OddProductIdentities

variable {Q : Type*} [Ring Q] {a b x t y z ss sr cs cr m n : Q}
  (h : OddProductIdentities a b x t y z ss sr cs cr m n)

include h

theorem cycle_commute (k l : Fin 4) :
    (![a * x, a * ss, b * t, b * sr] : Fin 4 → Q) k * ![a * x, a * ss, b * t, b * sr] l =
      ![a * x, a * ss, b * t, b * sr] l * ![a * x, a * ss, b * t, b * sr] k := by
  have hs := h.outer_sine_central
  have hr := h.inner_sine_central
  have axss : Commute (a * x) (a * ss) :=
    (((Commute.refl a).mul_right (hs a).symm).mul_left
      (h.left_first.symm.mul_right (hs x).symm))
  have axbt : Commute (a * x) (b * t) := by
    have e1 : a * x * (b * t) = a * (b * (x * t)) := by
      rw [mul_assoc, ← mul_assoc x, ← h.right_first.eq, mul_assoc b]
    have e2 : b * t * (a * x) = a * (b * (t * x)) := by
      rw [mul_assoc, ← mul_assoc t, ← h.left_second.eq, mul_assoc a, ← mul_assoc b,
        ← h.weights.eq, mul_assoc]
    change a * x * (b * t) = b * t * (a * x)
    rw [e1, e2, h.annihilated]
  have axbsr : Commute (a * x) (b * sr) :=
    ((h.weights.mul_right (hr a).symm).mul_left
      (h.right_first.symm.mul_right (hr x).symm))
  have assbt : Commute (a * ss) (b * t) :=
    ((h.weights.mul_right h.left_second).mul_left (hs (b * t)))
  have assbsr : Commute (a * ss) (b * sr) :=
    ((h.weights.mul_right (hr a).symm).mul_left (hs (b * sr)))
  have btbsr : Commute (b * t) (b * sr) :=
    (((Commute.refl b).mul_right (hr b).symm).mul_left
      (h.right_second.symm.mul_right (hr t).symm))
  fin_cases k <;> fin_cases l <;> first
    | rfl
    | exact axss.eq
    | exact axss.symm.eq
    | exact axbt.eq
    | exact axbt.symm.eq
    | exact axbsr.eq
    | exact axbsr.symm.eq
    | exact assbt.eq
    | exact assbt.symm.eq
    | exact assbsr.eq
    | exact assbsr.symm.eq
    | exact btbsr.eq
    | exact btbsr.symm.eq

theorem cycle_square :
    ∑ k, (![a * x, a * ss, b * t, b * sr] : Fin 4 → Q) k *
      ![a * x, a * ss, b * t, b * sr] k = 1 := by
  have hs := h.outer_sine_central
  have hr := h.inner_sine_central
  have e0 : a * x * (a * x) = a * a * (cs * cs) := by
    rw [mul_assoc, ← mul_assoc x, ← h.left_first.eq, mul_assoc a x, h.square_first, mul_assoc]
  have e1 : a * ss * (a * ss) = a * a * (ss * ss) := by
    rw [mul_assoc, ← mul_assoc ss, (hs a).eq, mul_assoc a ss, mul_assoc]
  have e2 : b * t * (b * t) = b * b * (cr * cr) := by
    rw [mul_assoc, ← mul_assoc t, ← h.right_second.eq, mul_assoc b t, h.square_second, mul_assoc]
  have e3 : b * sr * (b * sr) = b * b * (sr * sr) := by
    rw [mul_assoc, ← mul_assoc sr, (hr b).eq, mul_assoc b sr, mul_assoc]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e0, e1, e2, e3, ← mul_add, h.outer_circle, mul_one, add_assoc, ← mul_add, h.inner_circle,
    mul_one, h.weight_square]

theorem lift_commute (k l : Fin 4) (hkl : k ≠ l) :
    (![x, ss, 0, 0] : Fin 4 → Q) k * ![a * x, a * ss, b * t, b * sr] l =
      ![a * x, a * ss, b * t, b * sr] l * ![x, ss, 0, 0] k := by
  have hs := h.outer_sine_central
  have hr := h.inner_sine_central
  have xass : Commute x (a * ss) := h.left_first.symm.mul_right (hs x).symm
  have xbt : Commute x (b * t) := by
    have e1 : x * (b * t) = b * (x * t) := by
      rw [← mul_assoc, ← h.right_first.eq, mul_assoc]
    change x * (b * t) = b * t * x
    rw [e1, mul_assoc, h.annihilated]
  have xbsr : Commute x (b * sr) := h.right_first.symm.mul_right (hr x).symm
  fin_cases k <;> fin_cases l <;> first
    | exact absurd rfl hkl
    | exact xass.eq
    | exact xbt.eq
    | exact xbsr.eq
    | exact (hs _).eq
    | exact (zero_mul _).trans (mul_zero _).symm

theorem lift_anticommutator :
    ∑ k, ((![x, ss, 0, 0] : Fin 4 → Q) k * ![a * x, a * ss, b * t, b * sr] k +
      ![a * x, a * ss, b * t, b * sr] k * ![x, ss, 0, 0] k) = 2 * a := by
  have hs := h.outer_sine_central
  have e0 : x * (a * x) = a * (cs * cs) := by
    rw [← mul_assoc, ← h.left_first.eq, mul_assoc, h.square_first]
  have e0' : a * x * x = a * (cs * cs) := by rw [mul_assoc, h.square_first]
  have e1 : ss * (a * ss) = a * (ss * ss) := by
    rw [← mul_assoc, (hs a).eq, mul_assoc]
  have e1' : a * ss * ss = a * (ss * ss) := mul_assoc _ _ _
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, add_zero]
  rw [e0, e0', e1, e1', two_mul]
  have e : a * (cs * cs) + a * (ss * ss) = a := by rw [← mul_add, h.outer_circle, mul_one]
  rw [show a * (cs * cs) + a * (cs * cs) + (a * (ss * ss) + a * (ss * ss)) =
    (a * (cs * cs) + a * (ss * ss)) + (a * (cs * cs) + a * (ss * ss)) by abel, e]

theorem target_commute (k l : Fin 4) (hkl : k ≠ l) :
    (![a * x, a * ss, b * t, b * sr] : Fin 4 → Q) k * ![y, ss, z, cs * sr] l =
      ![y, ss, z, cs * sr] l * ![a * x, a * ss, b * t, b * sr] k := by
  have hs := h.outer_sine_central
  have hr := h.inner_sine_central
  have hc := h.outer_central
  have axz : Commute (a * x) z := h.left_fourth.mul_left h.commutator_first
  have asy : Commute (a * ss) y := h.left_third.mul_left (hs y)
  have asz : Commute (a * ss) z := h.left_fourth.mul_left (hs z)
  have cssr (w : Q) : Commute w (cs * sr) := (hc w).symm.mul_right (hr w).symm
  have bry : Commute (b * sr) y := h.right_third.mul_left (hr y)
  have brz : Commute (b * sr) z := h.right_fourth.mul_left (hr z)
  have bty : Commute (b * t) y := by
    have e1 : b * t * y - y * (b * t) = b * (t * y - y * t) := by
      rw [mul_sub, ← mul_assoc y, ← h.right_third.eq, mul_assoc, mul_assoc]
    have e2 : b * (t * y - y * t) = 0 := by
      rw [h.commutator_second, ← mul_assoc, mul_sub b, h.annihilated, sub_self, zero_mul]
    exact sub_eq_zero.mp (e1.trans e2)
  fin_cases k <;> fin_cases l <;> first
    | exact absurd rfl hkl
    | exact (hs _).symm.eq
    | exact axz.eq
    | exact asy.eq
    | exact asz.eq
    | exact (cssr _).eq
    | exact bty.eq
    | exact bry.eq
    | exact brz.eq

theorem target_anticommutator :
    ∑ k, ((![a * x, a * ss, b * t, b * sr] : Fin 4 → Q) k * ![y, ss, z, cs * sr] k +
      ![y, ss, z, cs * sr] k * ![a * x, a * ss, b * t, b * sr] k) =
    2 * (a * (cs * cs * m)) + 2 * (a * (ss * ss)) + 2 * (b * (cs * cr * n)) +
      2 * (b * (cs * (sr * sr))) := by
  have hs := h.outer_sine_central
  have hr := h.inner_sine_central
  have e0 : a * x * y + y * (a * x) = 2 * (a * (cs * cs * m)) := by
    rw [mul_assoc, ← mul_assoc y, ← h.left_third.eq, mul_assoc a y, ← mul_add,
      h.anticommutator_first, two_mul, two_mul, mul_add]
  have e1 : a * ss * ss + ss * (a * ss) = 2 * (a * (ss * ss)) := by
    rw [mul_assoc, ← mul_assoc ss, (hs a).eq, mul_assoc a ss, two_mul]
  have e2 : b * t * z + z * (b * t) = 2 * (b * (cs * cr * n)) := by
    rw [mul_assoc, ← mul_assoc z, ← h.right_fourth.eq, mul_assoc b z, ← mul_add,
      h.anticommutator_second, two_mul, two_mul, mul_add]
  have e3 : b * sr * (cs * sr) + cs * sr * (b * sr) = 2 * (b * (cs * (sr * sr))) := by
    have f1 : b * sr * (cs * sr) = b * (cs * (sr * sr)) := by
      rw [mul_assoc, ← mul_assoc sr, (hr cs).eq, mul_assoc cs]
    have f2 : cs * sr * (b * sr) = b * (cs * (sr * sr)) := by
      rw [mul_assoc, ← mul_assoc sr, (hr b).eq, mul_assoc b sr, ← mul_assoc cs, (h.outer_central b).eq,
        mul_assoc]
    rw [f1, f2, two_mul]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e0, e1, e2, e3]

end OddProductIdentities

end Bost.Asymptotic
