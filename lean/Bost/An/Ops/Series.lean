import Bost.An.Univ.Bounds
import Bost.An.Grass

/-!
# The cutoff identity for the integral operators

The one-segment Stokes formula and the square of the covariant derivative
are used before cutting off. The map `cut` multiplies a string kernel by
χ of the total duration. It is additive but need not preserve products.
The difference between the two products is the second term of (3.7).
-/

noncomputable section
open PowerSeries
namespace Bost.An.Ops

open Univ
variable {A B : Type*} [Ring A] [Ring B]

/-- The one-segment data, with the cutoff and its differential.
The units in both operator rings are the corresponding p-corners. -/
structure Calculus (A B : Type*) [Ring A] [Ring B] where
  d : A
  e : A
  y : A
  h : A
  D : B
  cut : A →+ B
  grad : A →+ B
  curvature : d * d = h + 1
  segment : d * e + e * d = y - 1
  atZero : cut h = D * D - 1
  leibniz : ∀ n, let a := coeff n (W e y h)
                 D * cut a + cut a * D = cut (d * a + a * d) + grad a

namespace Calculus
variable (c : Calculus A B)

def w (n : ℕ) := c.cut (coeff n (W c.e c.y c.h))
def κ (n : ℕ) := c.cut (k c.e c.y c.h n)
def sq (n : ℕ) := ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, c.w ij.1 * c.w ij.2

/-- The two terms of the long-time kernel. -/
def r (n : ℕ) :=
  c.cut (coeff n (W c.e c.y c.h * W c.e c.y c.h)) - c.sq n -
  c.grad (coeff n (W c.e c.y c.h))

theorem r_eq (n : ℕ) :
    c.r n = c.κ n - c.cut (coeff n (X * K c.e c.y c.h)) -
      (if n = 0 then c.D * c.D - 1 else 0) -
      (c.D * c.w n + c.w n * c.D) - c.sq n := by
  have hh := congrArg c.cut (congrArg (coeff n)
    (Univ.curvature c.d c.e c.y c.h c.curvature c.segment))
  simp only [map_add, map_sub, coeff_mul_C, coeff_C_mul, coeff_C, coeff_K] at hh
  rw [w, c.leibniz, map_add, r, κ]
  split_ifs with h
  · rw [ite_eq_left h, c.atZero] at hh
    rw [← hh]; abel
  · rw [ite_eq_right h, map_zero] at hh
    rw [← hh]; abel

variable [TopologicalSpace B] [IsTopologicalRing B] [T3Space B]

theorem hasSum_sq (hw : Summable c.w)
    (hww : Summable fun ij : ℕ × ℕ => c.w ij.1 * c.w ij.2) :
    HasSum c.sq ((∑' i, c.w i) * ∑' i, c.w i) := by
  rw [hw.tsum_mul_tsum_eq_tsum_sum_antidiagonal hw hww]
  exact (summable_sum_mul_antidiagonal_of_summable_mul hww).hasSum

omit [T3Space B] in
theorem hasSum_shift (hk : Summable c.κ) :
    HasSum (fun n => c.cut (coeff n (X * K c.e c.y c.h))) (∑' n, c.κ n) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [κ, coeff_zero_X_mul] using! hk.hasSum

def Q := c.D + ∑' n, c.w n
def R := ∑' n, c.r n
def S := c.D * c.R + (∑' n, c.w n) * c.R

theorem hasSum_r (hw : Summable c.w) (hk : Summable c.κ)
    (hww : Summable fun ij : ℕ × ℕ => c.w ij.1 * c.w ij.2) :
    HasSum c.r (1 - c.Q * c.Q) := by
  have h₀ : HasSum (fun n : ℕ => if n = 0 then c.D * c.D - 1 else 0) (c.D * c.D - 1) :=
    hasSum_ite_eq (0 : ℕ) (c.D * c.D - 1)
  have hs := (((hk.hasSum.sub (c.hasSum_shift hk)).sub h₀).sub
    ((hw.hasSum.mul_left c.D).add (hw.hasSum.mul_right c.D))).sub (c.hasSum_sq hw hww)
  rw [show c.r = _ from funext c.r_eq]
  convert hs using 1
  unfold Q
  noncomm_ring

theorem identities (hw : Summable c.w) (hk : Summable c.κ)
    (hww : Summable fun ij : ℕ × ℕ => c.w ij.1 * c.w ij.2) :
    c.R * c.S = c.S * c.R ∧ c.S ^ 2 = c.R ^ 2 - c.R ^ 3 := by
  have hr : c.R = 1 - c.Q * c.Q := (c.hasSum_r hw hk hww).tsum_eq
  have hs : c.S = c.Q * c.R := (add_mul _ _ _).symm
  rw [hs, hr]
  constructor <;> noncomm_ring

end Calculus
end Bost.An.Ops
