import Bost.An.Ops.PastK

/-! # Prepending one segment, or a pair of empty segments -/
noncomputable section
namespace Bost.An.Ops.Word
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A} {n : ℕ} {T : AddMonoid.End (space C p)} {F : Field H}

theorem E_eq (C : Conn H) (p : H → A) : (space.ops C p).e = Node.op C p false := by
  rw [Node.op,ite_eq_right (by decide : ¬false = true)]
  rfl

theorem E_form (C : Conn H) : Node.form C false = fun _ _ => 1 := by
  funext l y
  simp [Node.form]

theorem E_step (C : Conn H) (p : H → A) : Word 1 (space.ops C p).e (fun _ _ => 1) := by
  rw [E_eq,← E_form C]; exact step C p false

theorem prependE (h : Word n T F) :
    Word (n+1) ((space.ops C p).e * T) (fun l y => (-1:ℤ)^n • F (l+1) y) := by
  have hf : WordPast 1 (H:=H) (fun _ _ => 1) :=
    fun _ _ _ _ => ⟨Within.one _,fun _ _ => rfl⟩
  have he := (E_step C p).mul h hf 1 (by intros; simp)
  rw [Nat.add_comm] at he
  simp only [Nat.mul_one,one_mul,Nat.cast_one] at he
  exact he

theorem prependY (h : Word n T F) :
    Word (n+1) ((space.ops C p).y * T)
      (fun l y => C.y y.b l (l+1) y.v * F (l+1) y) := by
  have hf : WordPast 1 (Node.form C true) := by
    intro l hl x hx
    exact past_y C hl (by omega : l ≤ l+1) x (by omega)
  have he := (step C p true).mul h hf 0 (by
    intro l hl y
    exact (Degree.oneForm _).parity)
  rw [Nat.add_comm] at he
  simp only [Node.form,ite_true,Nat.mul_zero,pow_zero,one_smul,Nat.cast_one] at he
  exact he

theorem prependEE (h : Word n T F) :
    Word (n+2) ((space.ops C p).e * (space.ops C p).e * T)
      (fun l y => -F (l+2) y) := by
  have he := h.prependE.prependE
  have eq : (-1:ℤ)^(n+1) * (-1)^n = -1 := by
    rw [← pow_add,show n+1+n=n+n+1 by omega,pow_succ,Even.neg_one_pow ⟨_,rfl⟩,one_mul]
  simp only [smul_smul,eq,neg_one_smul,add_assoc,← mul_assoc] at he
  exact he

end Bost.An.Ops.Word
