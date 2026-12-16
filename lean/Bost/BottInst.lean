import Bost.KDefs

/-!
# The complex and real Bott clutching functions

Compactify the open unit ball by first sending v to v/(1-‖v‖),
then using inverse stereographic projection. The clutching maps on the
resulting spheres are multiplication by a unit complex number and left
multiplication by a unit octonion, respectively.
-/
noncomputable section
namespace Bost.Bott
variable {d : ℕ}

def a (v : Fin d → ℝ) := max 0 (1 - ‖v‖)
def b (v : Fin d → ℝ) := ∑ i, (v i)^2
def u (v : Fin d → ℝ) := (b v - a v ^ 2) / (b v + a v ^ 2)
def w (v : Fin d → ℝ) := 2 * a v / (b v + a v ^ 2)
def y (v : Fin d → ℝ) (i : Fin d) := w v * v i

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

theorem unit (v : Fin d → ℝ) : (u v)^2 + ∑ i, (y v i)^2 = 1 := by
  simp only [y,mul_pow, ← Finset.mul_sum]
  change (u v)^2 + w v ^ 2 * b v = 1
  have h := den v
  unfold u w
  field_simp
  ring

theorem at_infty (v : Fin d → ℝ) (h : 1 ≤ ‖v‖) : u v = 1 ∧ y v = 0 := by
  have ha : a v = 0 := max_eq_left (sub_nonpos.mpr h)
  have hb := den v
  simp only [ha,ne_eq, zero_pow, OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] at hb
  exact ⟨by simp [u,ha,hb.ne'],funext fun i => by simp [y,w,ha]⟩

/-- The inverse of stereographic projection onto the unit circle, precomposed with the radial
homeomorphism from the open unit interval to the line. It is `1` outside this interval. -/
def circle (v : Fin 1 → ℝ) : ℂ := (u v : ℂ) + (y v 0 : ℂ) * Complex.I

theorem circle_inv (v : Fin 1 → ℝ) : circle v * star (circle v) = 1 := by
  have h := unit v
  simp only [Fin.sum_univ_one] at h
  apply Complex.ext <;> simp [circle,Complex.mul_re, Complex.mul_im] <;> nlinarith

/-- The complex Bott class, with period `2`. -/
instance complex : BottData ℂ where
  d := 1
  c := 1
  Y v := Matrix.of fun _ _ => circle v
  Y' v := Matrix.of fun _ _ => star (circle v)
  cont_Y := continuous_matrix fun i j => by change Continuous circle; unfold circle; fun_prop
  cont_Y' := continuous_matrix fun i j => by
    change Continuous (fun v => star (circle v)); unfold circle; fun_prop
  mul_Y' v := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply,Fin.sum_univ_one,Matrix.one_apply,ite_eq_left (Subsingleton.elim i j)]
    exact circle_inv v
  Y'_mul v := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply,Fin.sum_univ_one,Matrix.one_apply,ite_eq_left (Subsingleton.elim i j),mul_comm]
    exact circle_inv v
  one_of_large v hv := by
    apply Matrix.ext
    intro i j
    change circle v = _
    simp [circle,(at_infty v hv).1,(at_infty v hv).2,Matrix.one_apply,Subsingleton.elim i j]
  one_of_large' v hv := by
    apply Matrix.ext
    intro i j
    change star (circle v) = _
    simp [circle,(at_infty v hv).1,(at_infty v hv).2,Matrix.one_apply,Subsingleton.elim i j]

/-- Left multiplication by the octonion with scalar part a and imaginary part b. -/
def oct (a : ℝ) (b : Fin 7 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![a, -b 0, -b 1, -b 2, -b 3, -b 4, -b 5, -b 6;
     b 0, a, -b 2, b 1, -b 4, b 3, b 6, -b 5;
     b 1, b 2, a, -b 0, -b 5, -b 6, b 3, b 4;
     b 2, -b 1, b 0, a, -b 6, b 5, -b 4, b 3;
     b 3, b 4, b 5, b 6, a, -b 0, -b 1, -b 2;
     b 4, -b 3, b 6, -b 5, b 0, a, b 2, -b 1;
     b 5, -b 6, -b 3, b 4, b 1, -b 2, a, b 0;
     b 6, b 5, -b 4, -b 3, b 2, b 1, -b 0, a]

set_option maxHeartbeats 0 in
theorem oct_norm (a : ℝ) (b : Fin 7 → ℝ) :
    oct a b * (oct a b).transpose = (a^2 + ∑ i, (b i)^2) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [oct, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem oct_one : oct 1 0 = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [oct]

theorem cont_oct : Continuous fun v : Fin 7 → ℝ => oct (u v) (y v) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [oct] <;> fun_prop

theorem oct_inv (v : Fin 7 → ℝ) : oct (u v) (y v) * (oct (u v) (y v)).transpose = 1 := by
  rw [oct_norm, unit, one_smul]

/-- The real Bott class, with period `8`. -/
instance real : BottData ℝ where
  d := 7
  c := 8
  Y v := oct (u v) (y v)
  Y' v := (oct (u v) (y v)).transpose
  cont_Y := cont_oct
  cont_Y' := continuous_matrix fun i j => cont_oct.matrix_elem j i
  mul_Y' := oct_inv
  Y'_mul v := mul_eq_one_comm.mp (oct_inv v)
  one_of_large v hv := by rw [(at_infty v hv).1, (at_infty v hv).2, oct_one]
  one_of_large' v hv := by rw [(at_infty v hv).1, (at_infty v hv).2, oct_one, Matrix.transpose_one]

end Bost.Bott

