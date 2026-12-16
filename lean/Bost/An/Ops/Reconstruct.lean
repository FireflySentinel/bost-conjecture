import Bost.An.Ops.Slope

/-! # Reconstruction of the last coefficient under the integral -/
noncomputable section
namespace Bost.An.Ops.Node
open Gr
variable {H : Type} [Group H] {x : Node H} {S : Finset ℤ} {n : ℕ}
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {p : H → A}

theorem integrates_of_old {f : Gr A} {F : Node H → Gr A} (hs : x.Covers S)
    (hf : ∀ I, (∀ i ∈ I, i ≤ x.l) → interior S f I = 0)
    (hF : ∀ y, (tree p).Reach n x y → ∀ I, (∀ i ∈ I, i ≤ y.l) →
      interior (S ∪ extra x.l n) (F y) I = 0)
    (h : ∀ (I : Finset ℤ), (∀ i ∈ I, i ≤ x.l) → x.l ∉ I → (tree p).Iter n x
      (fun y => (-1:ℤ)^(n*I.card) • F y (I ∪ extra x.l n)) (f I)) :
    Integrates p n x F f := by
  intro I hi
  by_cases hl : x.l ∈ I
  swap
  · exact h I hi hl
  let J := I.erase x.l
  have hj : ∀ i ∈ J, i ≤ x.l := fun i he => hi i (Finset.mem_erase.mp he).2
  let r := (-1:ℤ)^(n*I.card)
  have hh (i : ℤ) (hS : i ∈ S.erase x.l) :
      (tree p).Iter n x (fun y => r • ins i (F y) (J ∪ extra x.l n)) (ins i f J) := by
    obtain ⟨hne,hS⟩ := Finset.mem_erase.mp hS
    by_cases he : i ∈ J
    · simp only [ins_apply,he,Finset.mem_union,true_or,ite_true,smul_zero]
      exact Transition.Iter.zero _ _ _
    have hk : ∀ j ∈ insert i J, j ≤ x.l := by
      intro j hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact hs.old _ hS
      exact hj _ hk
    have hc : (insert i J).card = I.card := by
      rw [Finset.card_insert_of_notMem he,show J = I.erase x.l from rfl,Finset.card_erase_of_mem hl]
      have := Finset.card_pos.mpr ⟨_,hl⟩
      omega
    rw [ins_apply,ite_eq_right he]
    refine ((h _ hk (by simp [Ne.symm hne,J])).zsmul _).congr fun y _ => ?_
    rw [ins_extra _ (hs.old _ hS) _ _ he,hc,smul_comm]
  have ht : (tree p).Iter n x (fun y => r • interior S (F y) (J ∪ extra x.l n))
      (interior S f J) := by
    rw [hf J hj]
    refine (Transition.Iter.zero _ _ _).congr fun y hy => ?_
    rw [← interior_extra,hF y hy _ (fun i h' => (extra_le hj n i h').trans (reach hy).2.ge),
      smul_zero]
  have hr := ht.sub (Transition.Iter.sum hh)
  simp only [interior_apply,Gr.add_apply,Gr.sum_apply,← Finset.smul_sum,← smul_sub,
    ← Finset.add_sum_erase S _ hs.here,add_sub_cancel_right] at hr
  have hne : x.l ∉ J := Finset.notMem_erase _ _
  have hk : insert x.l J = I := Finset.insert_erase hl
  rw [ins_apply,ite_eq_right hne,hk] at hr
  have ha := hr.zsmul ((-1:ℤ)^(I.filter (· < x.l)).card)
  rw [smul_smul,← pow_add,Even.neg_one_pow ⟨_,rfl⟩,one_smul] at ha
  refine ha.congr fun y _ => ?_
  rw [ins_extra _ le_rfl _ _ hne,hk,smul_comm r,smul_smul,← pow_add,
    Even.neg_one_pow ⟨_,rfl⟩,one_smul]

end Bost.An.Ops.Node
