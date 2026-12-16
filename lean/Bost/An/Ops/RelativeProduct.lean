import Bost.An.Ops.RelativeWord

/-! # Composition of two relative integral formulas -/
noncomputable section
namespace Bost.An.Ops
open Gr Kernel Node space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A} {m n : ℕ}
variable {T U : AddMonoid.End (relative C p)} {F G : Field H}

namespace RelativeWord
theorem mul (ht : RelativeWord m T F) (hu : RelativeWord n U G)
    (hf : WordPast m F) (d : ℕ)
    (he : ∀ l, 0 ≤ l → ∀ y, bar (F l y) = (-1:ℤ)^(m+d) • F l y) :
    RelativeWord (m+n) (T*U) (fun l y => (-1:ℤ)^(n*d) • (F l y * G (l+m) y)) := by
  intro x hx u I hi a ha
  apply (ht x hx (U u) I hi a ha).bind
  intro y h
  obtain ⟨hxy,hl⟩ := Node.reach h
  obtain ⟨hw,hq⟩ := hf x.l x.hl y hl
  have hj : ∀ i ∈ I ∪ extra x.l m, i ≤ y.l := hl.symm ▸ extra_le hi m
  have hb := ((ha.flip m).mono hxy.le).mul hw
  apply (((hu y (Node.tail_reach hx h) u _ hj _ hb).smul (C.z y.b x.l (x.l+m) y.v)).zsmul
    ((-1:ℤ)^(m*I.card))).congr
  intro z hz
  have hyz := (Node.reach hz).1
  simp only [Node.integrand,Gr.smul_apply]
  rw [extra_card hi,flip_mul,← flip_add,flip_parity (he x.l x.hl y),
    ← hq z hyz,← hyz.z C x.hl (by omega) hl.ge,hl,extra_union,Finset.union_assoc,
    Nat.cast_add,← add_assoc x.l,C.z_concat z.tame z.v x.l (x.l+m) (x.l+m+n)]
  simp only [smul_mul_assoc,mul_smul_comm,map_zsmul,Gr.smul_apply,mul_assoc]
  rw [smul_comm (C.z z.b x.l (x.l+m) z.v),← mul_smul (C.z z.b x.l (x.l+m) z.v),smul_comm (C.z _ _ _ _ * C.z _ _ _ _),
    smul_comm (C.z _ _ _ _ * C.z _ _ _ _)]
  simp only [smul_smul,← pow_add,add_assoc]
  rw [show m*I.card + (n*(I.card+m)+n*(m+d)) =
    (m+n)*I.card+n*d+(n*m+n*m) by ring,pow_add _ _ (n*m+n*m),
    Even.neg_one_pow ⟨_,rfl⟩,mul_one]

end RelativeWord

theorem past_W (C : Conn H) (n : ℕ) : WordPast n (Wfield C n) := by
  intro l hl x hx
  cases n with
  | zero =>
    simp only [Wfield,W]
    exact ⟨fun I hn => (hn rfl).elim,fun _ _ => trivial⟩
  | succ n =>
    obtain ⟨ha,hb⟩ := past_K C n (l:=l+1) (by omega) x (by omega)
    simp only [Wfield,W]
    refine ⟨fun I h => ha I (fun e => h (by rw [Gr.smul_apply,e,smul_zero])),?_⟩
    intro y hy
    exact congrArg ((-1:ℤ)^n • ·) (hb y hy)

omit [Group H] in
theorem WordPast.weight (h : WordPast n F) : WordPast n (Ops.weight n F) := by
  intro l hl x hx
  obtain ⟨ha,hb⟩ := h l hl x hx
  unfold Ops.weight
  refine ⟨fun I hn => ha I (fun e => hn (by rw [Gr.smul_apply,e,smul_zero])),?_⟩
  intro y hy
  rw [hb y hy,len,len,hy.cuts _ hx.ge,hy.cuts _ (by omega)]

theorem relativeWW (C : Conn H) (p : H → A) (m n : ℕ) :
    RelativeWord (m+n) ((space.ops C p).w m * (space.ops C p).w n)
      (fun l y => (-1:ℤ)^n • (weight m (Wfield C m) l y * weight n (Wfield C n) (l+m) y)) := by
  have h := (relativeW C p m).mul (relativeW C p n) (past_W C m).weight 1
    (fun l _ y => (Degree.smul _ (degree_W C y.tame y.v m l)).parity)
  simpa only [Nat.mul_one] using h

end Bost.An.Ops
