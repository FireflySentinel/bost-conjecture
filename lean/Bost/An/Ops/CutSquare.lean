import Bost.An.Ops.Gradient
import Bost.An.Ops.RelativeLinear

/-! # Difference between the two cutoffs in a product -/
noncomputable section
namespace Bost.An.Ops
open Gr Kernel Node space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable (C : Conn H) (p : H → A)

def squareField (m n : ℕ) : Field H := fun l y =>
  (-1:ℤ)^n • (Wfield C m l y * Wfield C n (l+m) y)

theorem squareWord (m n : ℕ) :
    Word (m+n) (wOp C p m * wOp C p n) (squareField C m n) := by
  have h := (Word.wordW C p m).mul (Word.wordW C p n) (past_W C m) 1
    (fun l _ y => (degree_W C y.tame y.v m l).parity)
  simp only [Nat.mul_one] at h
  exact h

theorem squareInvariant (m n : ℕ) : Invariant (squareField C m n) := by
  intro l y t
  unfold squareField Wfield
  change (-1:ℤ)^n • (Kernel.W C y.b (Gr.translate y.v t) m l *
    Kernel.W C y.b (Gr.translate y.v t) n (l+m)) = _
  rw [(basic_W C y.tame m l).time,(basic_W C y.tame n (l+m)).time]

theorem squareHorizontal (m n : ℕ) : Horizontal (m+n) (squareField C m n) := by
  intro l y S hs h
  rw [squareField,map_zsmul,interior_mul,Wfield,Wfield,
    interior_W C y.tame hs y.v m l (fun i hi he => h i hi (by omega)),
    interior_W C y.tame hs y.v n (l+m) (fun i hi he => h i (by omega) (by omega)),
    zero_mul,mul_zero,add_zero,smul_zero]

def delta (m n : ℕ) : Field H := fun l y => (-1:ℤ)^n •
  ((cut (len y.v l m) * cut (len y.v (l+m) n) - cut (len y.v l (m+n))) •
    (Wfield C m l y * Wfield C n (l+m) y))

theorem deltaWord (m n : ℕ) :
    RelativeWord (m+n) ((space.ops C p).w m * (space.ops C p).w n -
        (space.ops C p).cut (wOp C p m * wOp C p n)) (delta C m n) := by
  have h := (relativeWW C p m n).sub
    ((squareWord C p m n).cut (squareInvariant C m n) (squareHorizontal C m n))
  refine Eq.mp (congrArg (RelativeWord (m+n) ((space.ops C p).w m * (space.ops C p).w n -
    (space.ops C p).cut (wOp C p m * wOp C p n))) ?_) h
  funext l y
  simp only [delta,weight,squareField,smul_mul_assoc,mul_smul_comm,sub_smul,mul_smul,
    smul_sub]
  rw [smul_comm (cut (len y.v l (m+n)))]
  rw [smul_comm (cut (len y.v (l+m) n))]

end Bost.An.Ops
