import Bost.An.Ops.InteriorK

/-! # Reading an extended column at a moved origin -/
noncomputable section
namespace Bost.An.Ops.Node
open Gr Kernel space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A}

def center (x : Node H) (u : relative C p) : Gr A := (x.move (-x.v x.l)).read u.val

def column (x : Node H) (u : relative C p) (J : Column) : A :=
  u.val.val (colRow x.b x.tame x.v x.l (x.cuts.before x.hl) x.c J)

theorem center_sum (x : Node H) (u : relative C p) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    HasSum (fun J : Column => terminal x.l (J.move x.l) I • x.column u J)
      (x.center u I) := by
  let y := x.move (-x.v x.l)
  have hs := columns u y.b y.tame y.v y.l (y.cuts.before y.hl) y.c I hi
  refine hs.congr_fun fun J => ?_
  have he : y.v y.l = 0 := by simp [y,move,Gr.translate]
  rw [he,cut_one (by norm_num : (0:ℝ) ≤ 2),one_smul]
  unfold column
  congr 2
  simp only [y,move,colRow,Row.atZero,Row.atCut,Function.comp_apply,Reidx.shift_apply,
    Gr.translate,zero_add,add_neg_cancel,neg_zero,add_zero,sub_eq_add_neg]

theorem read_move (x : Node H) (u : relative C p) (t : ℝ) (I : Finset ℤ)
    (hi : ∀ i ∈ I, i ≤ x.l) :
    (x.move t).read u.val I = cut (x.v x.l+t) • x.center u I := by
  let y := x.move t
  have hs := columns u y.b y.tame y.v y.l (y.cuts.before y.hl) y.c I hi
  refine hs.unique (((x.center_sum u I hi).const_smul (cut (x.v x.l+t))).congr_fun fun J => ?_)
  rw [smul_comm (cut (x.v x.l+t))]
  unfold column
  have hv : (fun i => y.v (i+y.l) - y.v y.l) = (fun i => x.v (i+x.l) - x.v x.l) := by
    funext i
    simp [y,move,Gr.translate]
  simp only [colRow,Row.atZero,Row.atCut,Function.comp_apply,Reidx.shift_apply,zero_add,hv]
  rfl

theorem read_center (x : Node H) (u : relative C p) (I : Finset ℤ)
    (hi : ∀ i ∈ I, i ≤ x.l) :
    x.read u.val I = cut (x.v x.l) • x.center u I := by
  have he : x.move 0 = x := by
    cases x; unfold move; congr 1; funext i; simp [Gr.translate]
  simpa only [he,add_zero] using x.read_move u 0 I hi

theorem recent_column (x : Node H) (u : relative C p) (J : Column) (h : x.column u J ≠ 0) :
    ∀ i ∈ J.move x.l, x.v x.l - 1 < x.v i ∧ i < x.l := by
  intro i hi
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
  have := J.property k hk
  refine ⟨?_,by omega⟩
  by_contra! he
  apply h
  apply (test u.val).recent _ k hk
  simp only [colRow,Row.atZero,Row.atCut,Function.comp_apply,Reidx.shift_apply,zero_add,sub_self]
  linarith

end Bost.An.Ops.Node
