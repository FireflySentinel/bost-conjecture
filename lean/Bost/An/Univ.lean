import Mathlib

/-!
# The universal series of Bost kernels

In the algebra of strings, E denotes one empty segment, Y the one-segment
integral of curvature, and H the initial curvature minus the unit. We use
the length variable X and the equivalent recursion
  K = H + Y K + E E K K,   W = E K.
Here E and Y have length one. This version never differentiates a word
to generate the next coefficient. It is valid before imposing graded
commutativity of scalar forms.
-/
noncomputable section
open PowerSeries
namespace Bost.An.Univ

variable {A : Type*} [Ring A]

def k (e y h : A) : ℕ → A
  | 0 => h
  | 1 => y * h
  | n + 2 => y * k e y h (n + 1) + e * e *
      ∑ i ∈ Finset.range (n + 1), k e y h (min i n) * k e y h (n - i)
termination_by n => n
decreasing_by all_goals omega

def K (e y h : A) : A⟦X⟧ := mk (k e y h)
def seg (a : A) : A⟦X⟧ := X * C a
def W (e y h : A) : A⟦X⟧ := seg e * K e y h

@[simp] theorem coeff_K (e y h : A) (n : ℕ) : coeff n (K e y h) = k e y h n := coeff_mk _ _

@[simp] theorem coeff_seg_zero (a : A) (P : A⟦X⟧) : coeff 0 (seg a * P) = 0 := by
  rw [seg, mul_assoc, coeff_zero_X_mul]

@[simp] theorem coeff_seg_succ (a : A) (P : A⟦X⟧) (n : ℕ) :
    coeff (n+1) (seg a * P) = a * coeff n P := by
  rw [seg, mul_assoc, coeff_succ_X_mul, coeff_C_mul]

theorem fixed (e y h : A) :
    K e y h = C h + seg y * K e y h + seg e * seg e * K e y h * K e y h := by
  ext n
  rw [mul_assoc (seg e * seg e), mul_assoc (seg e)]
  match n with
  | 0 => simp [k, seg]
  | 1 =>
    rw [map_add, map_add, coeff_seg_succ _ _ 0, coeff_seg_succ _ _ 0, coeff_seg_zero]
    simp [K, k]
  | n+2 =>
    simp only [map_add, coeff_K, coeff_seg_succ, coeff_C, Nat.succ_ne_zero, ite_false,
      zero_add]
    rw [k, mul_assoc e e, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (K e y h) * coeff j (K e y h)) n]
    congr 3
    exact Finset.sum_congr rfl fun i hi => by
      simp [min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

/-- A linear equation with no constant term in either multiplier. -/
theorem vanish (e y : A) (U V F : A⟦X⟧)
    (hf : F = seg y * F + seg e * seg e * F * U + seg e * seg e * V * F) : F = 0 := by
  have hz (n : ℕ) : coeff n F = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hh := congrArg (coeff n) hf
      rw [mul_assoc (seg e * seg e), mul_assoc (seg e * seg e),
        mul_assoc (seg e), mul_assoc (seg e)] at hh
      rw [hh]
      cases n with
      | zero => simp [seg]
      | succ n =>
        simp only [map_add, coeff_seg_succ, ih n (Nat.lt_succ_self n), mul_zero, zero_add]
        cases n with
        | zero => simp [seg]
        | succ n =>
          have h₁ : coeff n (F * U) = 0 := by
            rw [coeff_mul]
            exact Finset.sum_eq_zero fun ij hij => by
              have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
              rw [ih ij.1 (by omega), zero_mul]
          have h₂ : coeff n (V * F) = 0 := by
            rw [coeff_mul]
            exact Finset.sum_eq_zero fun ij hij => by
              have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
              rw [ih ij.2 (by omega), mul_zero]
          simp [h₁, h₂]
  exact PowerSeries.ext fun n => by rw [hz, map_zero]

end Bost.An.Univ

namespace Bost.An.Univ
variable {A : Type*} [Ring A]

private theorem deriv_error (D E Y H U : A)
    (hK : U = H + Y * U + E * E * U * U)
    (hH : D * H = H * D)
    (hY : D * Y - Y * D = H * E - E * H)
    (hE : D * (E * E) - E * E * D = Y * E - E * Y) :
    let F := D * U - U * D - (U * E * U - E * U * U)
    F = Y * F + E * E * F * U + E * E * U * F := by
  have h₁ : D * U - U * D =
      (H * E - E * H) * U + Y * (D * U - U * D) +
      (Y * E - E * Y) * U * U +
      E * E * (D * U - U * D) * U + E * E * U * (D * U - U * D) := by
    conv_lhs => rw [hK]
    rw [← hY, ← hE]
    calc
      _ = D * H - H * D + ((D * Y - Y * D) * U + Y * (D * U - U * D) +
          (D * (E * E) - E * E * D) * U * U +
          E * E * (D * U - U * D) * U + E * E * U * (D * U - U * D)) := by noncomm_ring
      _ = _ := by rw [hH, sub_self, zero_add]
  have h₂ : H = U - Y * U - E * E * U * U := by
    conv_rhs => lhs; lhs; rw [hK]
    abel
  dsimp only
  conv_lhs => rw [h₁, h₂]
  noncomm_ring

theorem bianchi (e y h : A) (D : A⟦X⟧)
    (hH : D * C h = C h * D)
    (hY : D * seg y - seg y * D = C h * seg e - seg e * C h)
    (hE : D * (seg e * seg e) - seg e * seg e * D = seg y * seg e - seg e * seg y) :
    D * K e y h - K e y h * D = K e y h * W e y h - W e y h * K e y h := by
  rw [W, ← mul_assoc (K e y h)]
  exact sub_eq_zero.mp (vanish e y _ _ _ (deriv_error _ _ _ _ _ (fixed e y h) hH hY hE))

end Bost.An.Univ

namespace Bost.An.Univ
variable {A : Type*} [Ring A]

private theorem curvature_aux (D E Y H U x : A)
    (hK : U = H + Y * U + E * E * U * U)
    (hD : D * U - U * D = U * (E * U) - E * U * U)
    (hE : D * E + E * D = Y - x) :
    D * (E * U) + E * U * D + H + E * U * (E * U) = U - x * U := by
  calc
    _ = (D * E + E * D) * U - E * (D * U - U * D) + H + E * U * (E * U) := by noncomm_ring
    _ = H + Y * U + E * E * U * U - x * U := by rw [hD, hE]; noncomm_ring
    _ = _ := by rw [← hK]

theorem curvature (d e y h : A)
    (hd : d * d = h + 1) (he : d * e + e * d = y - 1) :
    C d * W e y h + W e y h * C d + C h + W e y h * W e y h =
      K e y h - X * K e y h := by
  have hh : C d * C h = C h * C d := by
    rw [← map_mul, ← map_mul, show h = d * d - 1 by rw [hd, add_sub_cancel_right]]
    congr 1; noncomm_ring
  have hey : C d * seg e + seg e * C d = seg y - X := by
    rw [seg, seg, ← mul_assoc, (commute_X _).eq, mul_assoc, mul_assoc, ← mul_add,
      ← map_mul, ← map_mul, ← map_add, he, map_sub, map_one, mul_sub, mul_one]
  have hyy : C d * seg y - seg y * C d = C h * seg e - seg e * C h := by
    have sy : seg y = C d * seg e + seg e * C d + X := by rw [hey, sub_add_cancel]
    rw [sy, show h = d * d - 1 by rw [hd, add_sub_cancel_right], map_sub, map_one, map_mul,
      mul_add (C d) _ X, add_mul _ X, (commute_X _).eq]
    noncomm_ring
  have hee : C d * (seg e * seg e) - seg e * seg e * C d =
      seg y * seg e - seg e * seg y := by
    have sy : seg y = C d * seg e + seg e * C d + X := by rw [hey, sub_add_cancel]
    rw [sy, add_mul _ X, mul_add (seg e) _ X, (commute_X _).eq]
    noncomm_ring
  exact curvature_aux _ _ _ _ _ _ (fixed e y h) (bianchi e y h _ hh hyy hee) hey

end Bost.An.Univ
