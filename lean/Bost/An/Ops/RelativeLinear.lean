import Bost.An.Ops.PrefixGeneral

/-! # Linear combinations of relative kernels -/
noncomputable section
namespace Bost.An.Ops.RelativeWord
open Gr Kernel Node space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A} {n : ℕ}
variable {F G : Field H} {T U : AddMonoid.End (relative C p)}

theorem add (h : RelativeWord n T F) (k : RelativeWord n U G) :
    RelativeWord n (T+U) (fun l y => F l y + G l y) := by
  rw [relativeWord_iff] at h k ⊢
  intro x hx u I hi
  have he : x.center ((T+U) u) I = x.center (T u) I + x.center (U u) I := by
    simp only [center,read_eq (x.move (-x.v x.l)) _ hi]
    rfl
  rw [he]
  refine ((h x hx u I hi).add (k x hx u I hi)).congr fun y _ => ?_
  simp only [integrand,map_add,add_mul,Gr.smul_apply,Gr.add_apply,smul_add]

theorem sub (h : RelativeWord n T F) (k : RelativeWord n U G) :
    RelativeWord n (T-U) (fun l y => F l y - G l y) := by
  rw [relativeWord_iff] at h k ⊢
  intro x hx u I hi
  have he : x.center ((T-U) u) I = x.center (T u) I - x.center (U u) I := by
    simp only [center,read_eq (x.move (-x.v x.l)) _ hi]
    rfl
  rw [he]
  refine ((h x hx u I hi).sub (k x hx u I hi)).congr fun y _ => ?_
  simp only [integrand,map_sub,sub_mul,Gr.smul_apply,Gr.sub_apply,smul_sub]

theorem zero (C : Conn H) (p : H → A) (n : ℕ) :
    RelativeWord n (0 : AddMonoid.End (relative C p)) (fun _ _ => 0) := by
  rw [relativeWord_iff]
  intro x hx u I hi
  have he : x.center (0 : relative C p) I = 0 := by
    rw [center,read_eq (x.move (-x.v x.l)) _ hi]
    rfl
  rw [show (0 : AddMonoid.End (relative C p)) u = 0 from rfl,he]
  refine (Transition.Iter.zero _ _ _).congr fun y _ => ?_
  simp [integrand]

theorem sum {ι : Type*} {s : Finset ι} {T : ι → AddMonoid.End (relative C p)}
    {F : ι → Field H} (h : ∀ i ∈ s, RelativeWord n (T i) (F i)) :
    RelativeWord n (∑ i ∈ s, T i) (fun l y => ∑ i ∈ s, F i l y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero C p n
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Bost.An.Ops.RelativeWord
