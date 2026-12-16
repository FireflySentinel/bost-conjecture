import Bost.An.Ops.PrefixGeneral

/-! # The derivative term in the cutoff formula -/
noncomputable section
open PowerSeries
namespace Bost.An.Ops
open Gr Kernel Node space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A} {x y : Node H} {S : Finset ℤ} {n : ℕ}

abbrev wOp (C : Conn H) (p : H → A) (n : ℕ) :=
  coeff n (Univ.W (space.ops C p).e (space.ops C p).y (space.ops C p).h)

def gradField (C : Conn H) (n : ℕ) : Field H := fun l y =>
  (-1:ℤ)^(n+1) • (dcut y.v l n * Wfield C n l y)

theorem horizontal_grad (C : Conn H) (n : ℕ) : Horizontal n (gradField C n) := by
  intro l y S hs h
  rw [gradField,map_zsmul,interior_mul,dcut,Node.interior_smul,map_sub,
    interior_dv,interior_dv,ite_eq_left (h l le_rfl (by omega)),
    ite_eq_left (h (l+n) (by omega) le_rfl),sub_self,smul_zero,zero_mul,
    Wfield,interior_W C y.tame hs y.v n l h,mul_zero,add_zero,smul_zero]

theorem grad_move (u : relative C p) (hx : x.Tail) (hy : (tree p).Reach n x y)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) (hl : x.l ∉ I) :
    let t := -x.v x.l
    (mapHom (algebraMap ℝ A) (Wfield C n x.l y) *
        (y.move t).read ((clock C p).slope u)) (I ∪ extra x.l n) =
      (mapHom (algebraMap ℝ A) (gradField C n x.l y) * y.center u) (I ∪ extra x.l n) := by
  intro t
  obtain ⟨hp,he⟩ := reach hy
  have ht : (y.move t).Tail := tail_reach (y:=y) hx hy
  have htime : (y.move t).v (y.move t).l = len y.v x.l n := by
    change y.v y.l + -x.v x.l = _
    rw [len,he,hp.cuts _ le_rfl,sub_eq_add_neg]
  have hcent : (y.move t).center u = y.center u := by
    unfold center
    have hv : Gr.translate (Gr.translate y.v t) (-(Gr.translate y.v t y.l)) =
        Gr.translate y.v (-y.v y.l) := by
      funext i; simp only [Gr.translate]; ring
    unfold Node.read move
    simp only [hv]
  have hnot : x.l ∉ I ∪ extra x.l n := by simp [hl,extra]
  have hd : (Wfield C n x.l y * dv (x.l+n)) =
      (-1:ℤ)^(n+1) • (dv (x.l+n) * Wfield C n x.l y) := by
    rw [← bar_bar (Wfield C n x.l y)] -- move the right generator across W
    rw [bar_mul_dv,bar_bar,show bar (Wfield C n x.l y) = _ from
      (degree_W C y.tame y.v n x.l).parity,mul_smul_comm]
  rw [Gr.mul_congr (fun _ _ => rfl) (fun J hj => slope ht u J
    (fun i hm => (extra_le hi n i (hj hm)).trans he.ge)),normal,htime,hcent,
    show (y.move t).l = x.l+n from he,mul_smul_comm,← mul_assoc,
    ← mapHom_dv (algebraMap ℝ A),← map_mul,hd,gradField,dcut,smul_mul_assoc,
    sub_mul,map_zsmul,map_zsmul,mapReal_smul,map_sub,smul_mul_assoc,smul_mul_assoc,
    smul_mul_assoc,sub_mul,map_mul,mapHom_dv,mul_assoc]
  simp only [map_mul,mapHom_dv,mul_assoc,Gr.smul_apply,Gr.sub_apply,dv_mul_apply,ite_eq_right hnot,sub_zero]
  rw [smul_comm]

end Bost.An.Ops
