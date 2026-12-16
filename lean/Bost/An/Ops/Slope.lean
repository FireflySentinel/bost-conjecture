import Bost.An.Ops.Tangent

/-! # The cutoff derivative in absolute coordinates -/
noncomputable section
namespace Bost.An.Ops.Node
open Gr space Kernel
variable {H : Type} [Group H] {x : Node H} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable [CompleteSpace A] {C : Conn H} {p : H → A}

def normal (x : Node H) (u : relative C p) :=
  deriv cut (x.v x.l) • (dv x.l * x.center u)

theorem normal_interior {S : Finset ℤ} (hs : x.Covers S) (u : relative C p)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    interior S (x.normal u) I = deriv cut (x.v x.l) • x.center u I := by
  rw [normal,Node.interior_smul,interior_mul,interior_dv,ite_eq_left hs.here,one_mul,
    bar_dv,neg_mul,Gr.smul_apply,Gr.add_apply,Gr.neg_apply,dv_mul_apply]
  split
  · rw [center_horizontal u hs _ (fun j hj => hi _ (Finset.mem_erase.mp hj).2),smul_zero,
      neg_zero,add_zero]
  rw [neg_zero,add_zero]

theorem slope (hx : x.Tail) (u : relative C p)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    x.read ((clock C p).slope u) I = x.normal u I := by
  obtain ⟨S,k,hs⟩ := neighborhood hx
  have he : (x.read (D u.val) - x.normal u) I = x.read ((space.ops C p).D u).val I := by
    apply hs.covers.eq _ (hs.covers.horizontal _) _ I hi
    · intro J hj
      rw [map_sub,Gr.sub_apply,hs.interior_D hx u J hj,normal_interior hs.covers u J hj,
        sub_self]
    intro J hj hl
    rw [Gr.sub_apply,normal,Gr.smul_apply,dv_mul_apply,ite_eq_right hl,smul_zero,
      sub_zero,D_old hx u J hj hl]
  rw [Gr.sub_apply,read_eq _ _ hi,read_eq _ _ hi] at he
  rw [read_eq _ _ hi]
  change (D u.val).val (x.row I hi) - ((space.ops C p).D u).val.val (x.row I hi) = _
  rw [← he]; abel

end Bost.An.Ops.Node
