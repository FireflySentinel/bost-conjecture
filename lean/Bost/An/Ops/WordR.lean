import Bost.An.Ops.GradWord
import Bost.An.Ops.CutSquare

/-! # The R coefficients as iterated integrals -/
noncomputable section
open PowerSeries
namespace Bost.An.Ops
open Gr Kernel Node space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable (C : Conn H) (p : H → A)

def deltaOp (m n : ℕ) := (space.ops C p).w m * (space.ops C p).w n -
    (space.ops C p).cut (wOp C p m * wOp C p n)

theorem r_op (n : ℕ) :
    (space.ops C p).r n = plusGrad C p n -
      ∑ i ∈ Finset.range (n+1), deltaOp C p i (n-i) := by
  let c := space.ops C p
  let w := Univ.W c.e c.y c.h
  rw [Calculus.r,Calculus.sq,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i w * coeff j w) n,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => c.w i * c.w j) n,
    map_sum]
  simp only [deltaOp,Finset.sum_sub_distrib]
  have he : c.grad (coeff n w) = -plusGrad C p n := rfl
  rw [he]
  unfold wOp
  abel

abbrev Rfield (C : Conn H) (n : ℕ) : Field H := fun l y => Kernel.R C y.b y.v n l

theorem r_field (n : ℕ) :
    Rfield C n = fun l y => gradField C n l y -
      ∑ i ∈ Finset.range (n+1), delta C i (n-i) l y := by
  funext l y
  simp only [Rfield,Kernel.R,gradField,delta,Wfield,pow_succ,mul_neg_one,neg_smul]
  rw [neg_add,sub_eq_add_neg]
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem relativeR (n : ℕ) :
    RelativeWord n ((space.ops C p).r n) (Rfield C n) := by
  rw [r_op,r_field]
  refine (relativeGrad C p n).sub (RelativeWord.sum fun i hi => ?_)
  have h := deltaWord C p i (n-i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at h
  exact h

end Bost.An.Ops
