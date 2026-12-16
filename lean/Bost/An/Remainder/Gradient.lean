import Bost.An.Ops.WordR

/-! # The derivative of the cutoff on the curvature series -/
noncomputable section
open PowerSeries
namespace Bost.An.Ops
open Gr Kernel Node space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A} {x y : Node H} {S : Finset ℤ} {n : ℕ}

def gradKField (C : Conn H) (n : ℕ) : Field H := fun l y =>
  (-1:ℤ)^(n+2) • (dcut y.v l n * Word.K C n l y)

theorem horizontal_gradK (C : Conn H) (n : ℕ) : Horizontal n (gradKField C n) := by
  intro l y S hs h
  rw [gradKField,map_zsmul,interior_mul,dcut,Node.interior_smul,map_sub,
    interior_dv,interior_dv,ite_eq_left (h l le_rfl (by omega)),
    ite_eq_left (h (l+n) (by omega) le_rfl),sub_self,smul_zero,zero_mul,
    Word.K,interior_K C y.tame hs y.v n l h,mul_zero,add_zero,smul_zero]

theorem gradK_move (u : relative C p) (hx : x.Tail) (hy : (tree p).Reach n x y)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) (hl : x.l ∉ I) :
    let t := -x.v x.l
    (mapHom (algebraMap ℝ A) (Word.K C n x.l y) *
        (y.move t).read ((clock C p).slope u)) (I ∪ extra x.l n) =
      (mapHom (algebraMap ℝ A) (gradKField C n x.l y) * y.center u) (I ∪ extra x.l n) := by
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
  have hd : (Word.K C n x.l y * dv (x.l+n)) =
      (-1:ℤ)^(n+2) • (dv (x.l+n) * Word.K C n x.l y) := by
    rw [← bar_bar (Word.K C n x.l y)] -- move the right generator across K
    rw [bar_mul_dv,bar_bar,show bar (Word.K C n x.l y) = _ from
      (degree_K C y.tame y.v n x.l).parity,mul_smul_comm]
  rw [Gr.mul_congr (fun _ _ => rfl) (fun J hj => slope ht u J
    (fun i hm => (extra_le hi n i (hj hm)).trans he.ge)),normal,htime,hcent,
    show (y.move t).l = x.l+n from he,mul_smul_comm,← mul_assoc,
    ← mapHom_dv (algebraMap ℝ A),← map_mul,hd,gradKField,dcut,smul_mul_assoc,
    sub_mul,map_zsmul,map_zsmul,mapReal_smul,map_sub,smul_mul_assoc,smul_mul_assoc,
    smul_mul_assoc,sub_mul,map_mul,mapHom_dv,mul_assoc]
  simp only [map_mul,mapHom_dv,mul_assoc,Gr.smul_apply,Gr.sub_apply,dv_mul_apply,ite_eq_right hnot,sub_zero]
  rw [smul_comm]

abbrev plusGradK (C : Conn H) (p : H → A) (n : ℕ) :=
  (clock C p).applyTo (clock C p).slope (Word.k C p n)

theorem center_gradientK (x : Node H) (u : relative C p) (n : ℕ)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) (hl : x.l ∉ I) :
    x.center (plusGradK C p n u) I =
      (x.move (-x.v x.l)).read (Word.k C p n ((clock C p).slope u)) I := by
  let y := x.move (-x.v x.l)
  let a := Word.k C p n ((clock C p).slope u)
  change y.read (eval C p a).val I = _
  rw [read_eq y _ hi,read_eq y _ hi]
  apply ((reset_eq a).restrict _ _ _).symm
  · simp [y,row,Row.atCut,move,Gr.translate]
  simp [y,row,Row.atCut,move,sub_eq_zero,hl]

theorem relativeGradK (C : Conn H) (p : H → A) (n : ℕ) :
    RelativeWord n (plusGradK C p n) (gradKField C n) := by
  rw [relativeWord_iff]
  intro x hx u
  obtain ⟨S,hs,hj⟩ := cover hx
  refine integrates_of_old hs (center_horizontal _ hs) ?_ ?_
  · intro y hy J hJ
    obtain ⟨hp,hl⟩ := reach hy
    exact integrand_horizontal _ _ _ _ (hs.extend hp hl)
      (horizontal_gradK C n x.l y _ (hs.jumps hj hy) (hs.range n)) J hJ
  intro I hi hl
  rw [center_gradientK x u n I hi hl]
  let t := -x.v x.l
  have h := move_iter t (Word.wordK C p n (x.move t) ((clock C p).slope u)
    I hi 1 (Within.one _))
  simp only [flip_one,map_one,one_mul] at h
  refine h.congr fun y hy => ?_
  change (-1:ℤ)^(n*I.card) • (C.z y.b x.l (x.l+n) (Gr.translate y.v t) •
    (mapHom (algebraMap ℝ A) (Word.K C n x.l (y.move t)) *
      (y.move t).read ((clock C p).slope u)) (I ∪ extra x.l n)) = _
  have he : Word.K C n x.l (y.move t) = Word.K C n x.l y :=
    (basic_K C y.tame n x.l).time y.v t
  rw [C.translate_z y.tame,he,gradK_move u hx hy I hi hl,integrand,Gr.smul_apply]

end Bost.An.Ops
