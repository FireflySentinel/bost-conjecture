import Bost.An.Ops.Word

/-! # Linear combinations of kernels of the same length -/
noncomputable section
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A}

def Node.probe (x : Node H) (a : Gr ℝ) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    space C p →+ A where
  toFun u := (mapHom (algebraMap ℝ A) a * x.read u) I
  map_zero' := by
    rw [Gr.mul_apply]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [Node.read_eq _ _ (fun i h => hi i (Finset.mem_sdiff.mp h).1)]
    change _ • (_ * (0:A)) = _
    rw [mul_zero,smul_zero]
  map_add' u v := by
    simp only [Gr.mul_apply,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hj : ∀ i ∈ I \ J, i ≤ x.l := fun i h => hi i (Finset.mem_sdiff.mp h).1
    rw [Node.read_eq _ _ hj,Node.read_eq _ _ hj,Node.read_eq _ _ hj,← smul_add,← mul_add]
    rfl

namespace Word
variable {n : ℕ} {T U : AddMonoid.End (space C p)} {F G : Field H}

theorem add (h : Word n T F) (k : Word n U G) :
    Word n (T+U) (fun l y => F l y + G l y) := by
  intro x u I hi a ha
  have he := (x.probe a I hi).map_add (T u) (U u)
  change (Node.tree p).Iter _ _ _ (x.probe a I hi (T u + U u))
  rw [he]
  refine ((h x u I hi a ha).add (k x u I hi a ha)).congr fun y _ => ?_
  simp only [mul_add,map_add,add_mul,Gr.add_apply,smul_add]

theorem zero (C : Conn H) (p : H → A) (n : ℕ) :
    Word n (0 : AddMonoid.End (space C p)) (fun _ _ => 0) := by
  intro x u I hi a _
  change (Node.tree p).Iter _ _ _ (x.probe (C:=C) (p:=p) a I hi 0)
  rw [map_zero]
  refine (Transition.Iter.zero _ _ _).congr fun y _ => ?_
  simp

theorem sum {ι : Type*} {s : Finset ι} {T : ι → AddMonoid.End (space C p)} {F : ι → Field H}
    (h : ∀ i ∈ s, Word n (T i) (F i)) :
    Word n (∑ i ∈ s, T i) (fun l y => ∑ i ∈ s, F i l y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero C p n
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Word
end Bost.An.Ops
