import Bost.An.Ops.HorizontalEq

/-! # Contraction commutes with fiber integration up to the degree sign -/
noncomputable section
namespace Bost.An.Ops.Node
open Gr
variable {H : Type} [Group H] {x : Node H} {S : Finset ℤ} {n : ℕ}
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {p : H → A}

omit [NormedAlgebra ℝ A] in
theorem ins_extra (g : Gr A) {i l : ℤ} (hi : i ≤ l) (I : Finset ℤ) (n : ℕ) :
    i ∉ I → ins i g (I ∪ extra l n) =
      (-1:ℤ)^((insert i I).filter (· < i)).card • g (insert i I ∪ extra l n) := by
  intro h
  have he : i ∉ I ∪ extra l n := by simp [extra,h,not_lt.mpr hi]
  have hf : (insert i (I ∪ extra l n)).filter (· < i) = (insert i I).filter (· < i) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_union,extra,Finset.mem_Ioc]
    by_cases hk : k < i
    · simp [hk,show ¬l < k by omega]
    simp [hk]
  rw [ins_apply,ite_eq_right he,hf,Finset.insert_union]

omit [NormedAlgebra ℝ A] in
theorem interior_extra (g : Gr A) (l : ℤ) (I : Finset ℤ) (n : ℕ) :
    interior (S ∪ extra l n) g (I ∪ extra l n) = interior S g (I ∪ extra l n) := by
  rw [interior_apply,interior_apply,Gr.sum_apply,Gr.sum_apply]
  symm
  refine Finset.sum_subset Finset.subset_union_left fun i hi he => ?_
  rw [ins_apply,ite_eq_left (Finset.mem_union_right _ ((Finset.mem_union.mp hi).resolve_left he))]

def Integrates (p : H → A) (n : ℕ) (x : Node H) (F : Node H → Gr A) (f : Gr A) :=
  ∀ (I : Finset ℤ), (∀ i ∈ I, i ≤ x.l) → (tree p).Iter n x
    (fun y => (-1:ℤ)^(n*I.card) • F y (I ∪ extra x.l n)) (f I)

theorem Integrates.horizontal {f : Gr A} {F : Node H → Gr A} (h : Integrates p n x F f)
    (hs : x.Covers S)
    (hf : ∀ y, (tree p).Reach n x y → ∀ I, (∀ i ∈ I, i ≤ y.l) →
      interior (S ∪ extra x.l n) (F y) I = 0)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) : interior S f I = 0 := by
  let r := (-1:ℤ)^(n*(I.card+1))
  have hh (i : ℤ) (hS : i ∈ S) :
      (tree p).Iter n x (fun y => r • ins i (F y) (I ∪ extra x.l n)) (ins i f I) := by
    by_cases he : i ∈ I
    · simp only [ins_apply,he,Finset.mem_union,true_or,ite_true,smul_zero]
      exact Transition.Iter.zero _ _ _
    have hj : ∀ j ∈ insert i I, j ≤ x.l := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hs.old _ hS
      exact hi _ hj
    rw [ins_apply,ite_eq_right he]
    refine ((h _ hj).zsmul _).congr fun y _ => ?_
    rw [ins_extra _ (hs.old _ hS) _ _ he,Finset.card_insert_of_notMem he,smul_comm]
  rw [interior_apply,Gr.sum_apply]
  refine (Transition.Iter.sum hh).unique ?_
  refine (Transition.Iter.zero _ _ _).congr fun y hy => ?_
  rw [← Finset.smul_sum,← Gr.sum_apply,← interior_apply,← interior_extra,
    hf y hy _ (fun i h' => (extra_le hi n i h').trans (reach hy).2.ge),smul_zero]

end Bost.An.Ops.Node
