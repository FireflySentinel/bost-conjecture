import Bost.Projection.Pair

/-! # Polynomial identities on the range of the square of the first operator -/
noncomputable section
namespace Bost.Proj

variable {A : Type*} [NormedRing A] {c : Scale} {x y : A}

def geom (x : A) := 1 + x + x^2 + x^3 + x^4 + x^5
def upper (x y : A) := geom x * (y*(x*x))

namespace Pair

theorem sixth (h : Pair c x y) : c.Size 12 (x^6) := h.sx.pow (by decide : 0 < 6)

theorem size_geom (h : Pair c x y) (h1 : ‖(1:A)‖ ≤ 1) : c.Size 11 (geom x) := by
  have h₂ := ((Scale.Size.unit (c:=c) h1).add h.sx).add (h.sx.pow (by decide : 0 < 2))
  have h₄ := (h₂.add (h.sx.pow (by decide : 0 < 3))).add (h.sx.pow (by decide : 0 < 4))
  exact h₄.add (h.sx.pow (by decide : 0 < 5))

theorem size_upper (h : Pair c x y) (h1 : ‖(1:A)‖ ≤ 1) : c.Size 17 (upper x y) :=
  (h.size_geom h1).mul (h.sy.mul (h.sx.mul h.sx))

theorem comm_one (h : Pair c x y) : c.Err 16 (x*(y*(x*x))) ((y*(x*x))*x) := by
  rw [show (y*(x*x))*x = y*(x*(x*x)) by simp only [mul_assoc]]
  exact h.comm

theorem comm_step (h : Pair c x y) {k n : ℕ}
    (hs : c.Size k (x^n)) {m : ℕ} (he : c.Err m (x^n*(y*(x*x))) ((y*(x*x))*x^n)) :
    c.Err (max (2+m) (16+k)+1) (x^(n+1)*(y*(x*x))) ((y*(x*x))*x^(n+1)) := by
  have h₁ := he.lmul h.sx
  have h₂ := h.comm_one.rmul hs
  rw [← mul_assoc x (y*(x*x))] at h₁
  rw [pow_succ',mul_assoc x (x^n),← mul_assoc (y*(x*x)) x]
  exact h₁.trans h₂

theorem comm_two (h : Pair c x y) : c.Err 19 (x^2*(y*(x*x))) ((y*(x*x))*x^2) := by
  have hh : c.Err 16 (x^1*(y*(x*x))) ((y*(x*x))*x^1) := by simpa only [pow_one] using h.comm_one
  exact h.comm_step (h.sx.pow (by decide : 0 < 1)) hh

theorem comm_three (h : Pair c x y) : c.Err 22 (x^3*(y*(x*x))) ((y*(x*x))*x^3) :=
  h.comm_step (h.sx.pow (by decide : 0 < 2)) h.comm_two

theorem comm_four (h : Pair c x y) : c.Err 25 (x^4*(y*(x*x))) ((y*(x*x))*x^4) :=
  h.comm_step (h.sx.pow (by decide : 0 < 3)) h.comm_three

theorem comm_five (h : Pair c x y) : c.Err 28 (x^5*(y*(x*x))) ((y*(x*x))*x^5) :=
  h.comm_step (h.sx.pow (by decide : 0 < 4)) h.comm_four

theorem comm_six (h : Pair c x y) : c.Err 31 (x^6*(y*(x*x))) ((y*(x*x))*x^6) :=
  h.comm_step (h.sx.pow (by decide : 0 < 5)) h.comm_five

theorem comm_geom (h : Pair c x y) : c.Err 29 (geom x*(y*(x*x))) ((y*(x*x))*geom x) := by
  simp only [geom,add_mul,mul_add,one_mul,mul_one]
  exact ((((h.comm_one.add_left (y*(x*x))).add h.comm_two).add h.comm_three).add h.comm_four).add
    h.comm_five

theorem comm_upper (h : Pair c x y) (h1 : ‖(1:A)‖ ≤ 1) :
    c.Err 42 (x^6 * upper x y) (upper x y * x^6) := by
  have he : x^6 * geom x = geom x * x^6 := by unfold geom; noncomm_ring
  rw [upper,← mul_assoc,he,mul_assoc,mul_assoc]
  exact h.comm_six.lmul (h.size_geom h1)

theorem lower_square (h : Pair c x y) : c.Err 22 ((y*(x*x))*(y*(x*x))) (x^6-x^7) := by
  have h₁ := h.comm_two.lmul h.sy
  have h₂ := h.sq.rmul (h.sx.mul h.sx)
  rw [show (x*(x*(x*x)) - x*(x*(x*(x*x))))*(x*x) = x^6-x^7 by noncomm_ring] at h₂
  simp only [pow_two,mul_assoc] at h₁ h₂ ⊢
  exact h₁.trans h₂

theorem upper_lower (h : Pair c x y) (h1 : ‖(1:A)‖ ≤ 1) :
    c.Err 33 (upper x y * (y*(x*x))) (x^6-x^6*x^6) := by
  have hh := h.lower_square.lmul (h.size_geom h1)
  rw [show geom x * (x^6-x^7) = x^6-x^6*x^6 by unfold geom; noncomm_ring] at hh
  rw [upper,mul_assoc (geom x)]
  exact hh

theorem lower_upper (h : Pair c x y) (h1 : ‖(1:A)‖ ≤ 1) :
    c.Err 36 ((y*(x*x)) * upper x y) (x^6-x^6*x^6) := by
  rw [upper,← mul_assoc (y*(x*x))]
  exact (h.comm_geom.symm.rmul (h.sy.mul (h.sx.mul h.sx))).trans (h.upper_lower h1)

end Pair
end Bost.Proj
