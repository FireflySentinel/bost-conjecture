import Bost.An.Remainder.Identity
import Bost.An.Remainder.Gradient
import Bost.An.Remainder.Mixed

/-! # Integral kernels for both terms in the error identities -/
noncomputable section
open PowerSeries
namespace Bost.An.Ops
open Gr Kernel Node space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

variable (C : Conn H) (p : H → A)

def crossField (n : ℕ) : Field H := fun l y =>
  (∑ i ∈ Finset.range (n+1), (fieldKW C i (n-i) l y - fieldWK C i (n-i) l y)) -
    gradKField C n l y

def krField (n : ℕ) : Field H := fun l y =>
  ∑ i ∈ Finset.range (n+1), (-1:ℤ)^((n-i)*2) •
    (weight i (Word.K C i) l y * Rfield C (n-i) (l+i) y)

theorem cross_op (n : ℕ) :
    coeff n (space.ops C p).cross =
      (∑ i ∈ Finset.range (n+1), (opKW C p i (n-i) - opWK C p i (n-i))) - plusGradK C p n := by
  let c := space.ops C p
  have hd : c.κ n * c.D - c.D * c.κ n =
      -c.cut (c.d * Word.k C p n - Word.k C p n * c.d) - plusGradK C p n :=
    (clock C p).cut_even (Word.k C p n)
  have he : c.d * Word.k C p n - Word.k C p n * c.d =
      ∑ i ∈ Finset.range (n+1), (Word.k C p i * wOp C p (n-i) - wOp C p i * Word.k C p (n-i)) :=
    c.bianchi_coeff n
  rw [c.coeff_cross,hd,he,map_sum]
  simp only [opKW,opWK,map_sub,Finset.sum_sub_distrib]
  abel

theorem relativeCross (n : ℕ) :
    RelativeWord n (coeff n (space.ops C p).cross) (crossField C n) := by
  rw [cross_op]
  unfold crossField
  refine (RelativeWord.sum fun i hi => ?_).sub (relativeGradK C p n)
  have h := (relativeKW C p i (n-i)).sub (relativeWK C p i (n-i))
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at h
  exact h

theorem relativeKr (n : ℕ) :
    RelativeWord n (coeff n (space.ops C p).kr) (krField C n) := by
  rw [Calculus.kr,Calculus.coeff_prod_range,Calculus.ks,Calculus.rs]
  unfold krField
  simp only [coeff_mk]
  refine RelativeWord.sum fun i hi => ?_
  have h := (relativeK C p i).mul (relativeR C p (n-i)) (pastK C i).weight 2
    (fun l _ y => (Degree.smul _ (degree_K C y.tame y.v i l)).parity)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at h
  exact h

end Bost.An.Ops
