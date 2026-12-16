import Bost.An.Ops.Gradient

/-! # Integral formula for the normal derivative operator -/
noncomputable section
open PowerSeries
namespace Bost.An.Ops
open Gr Kernel Node space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A} {x : Node H} {n : ℕ}

abbrev plusGrad (C : Conn H) (p : H → A) (n : ℕ) :=
  (clock C p).applyTo (clock C p).slope (wOp C p n)

theorem center_gradient (x : Node H) (u : relative C p) (n : ℕ)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) (hl : x.l ∉ I) :
    x.center (plusGrad C p n u) I =
      (x.move (-x.v x.l)).read (wOp C p n ((clock C p).slope u)) I := by
  let y := x.move (-x.v x.l)
  let a := wOp C p n ((clock C p).slope u)
  change y.read (eval C p a).val I = _
  rw [read_eq y _ hi,read_eq y _ hi]
  apply ((reset_eq a).restrict _ _ _).symm
  · simp [y,row,Row.atCut,move,Gr.translate]
  simp [y,row,Row.atCut,move,sub_eq_zero,hl]

theorem relativeGrad (C : Conn H) (p : H → A) (n : ℕ) :
    RelativeWord n (plusGrad C p n) (gradField C n) := by
  rw [relativeWord_iff]
  intro x hx u
  obtain ⟨S,hs,hj⟩ := cover hx
  refine integrates_of_old hs (center_horizontal _ hs) ?_ ?_
  · intro y hy J hJ
    obtain ⟨hp,hl⟩ := reach hy
    exact integrand_horizontal _ _ _ _ (hs.extend hp hl)
      (horizontal_grad C n x.l y _ (hs.jumps hj hy) (hs.range n)) J hJ
  intro I hi hl
  rw [center_gradient x u n I hi hl]
  let t := -x.v x.l
  have h := move_iter t (Word.wordW C p n (x.move t) ((clock C p).slope u)
    I hi 1 (Within.one _))
  simp only [flip_one,map_one,one_mul] at h
  refine h.congr fun y hy => ?_
  change (-1:ℤ)^(n*I.card) • (C.z y.b x.l (x.l+n) (Gr.translate y.v t) •
    (mapHom (algebraMap ℝ A) (Wfield C n x.l (y.move t)) *
      (y.move t).read ((clock C p).slope u)) (I ∪ extra x.l n)) = _
  have he : Wfield C n x.l (y.move t) = Wfield C n x.l y :=
    (basic_W C y.tame n x.l).time y.v t
  rw [C.translate_z y.tame,he,grad_move u hx hy I hi hl,integrand,Gr.smul_apply]

end Bost.An.Ops
