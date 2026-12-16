import Bost.An.Ops.Cover

/-! # Reconstructing the coefficient involving the current cut -/
noncomputable section
namespace Bost.An.Ops.Node
open Gr
variable {H : Type} {x y : Node H} {S : Finset ℤ} {n : ℕ} {A : Type*} [Ring A]

theorem Covers.eq (hs : x.Covers S) {f g : Gr A}
    (hf : ∀ I, (∀ i ∈ I, i ≤ x.l) → interior S f I = 0)
    (hg : ∀ I, (∀ i ∈ I, i ≤ x.l) → interior S g I = 0)
    (he : ∀ I, (∀ i ∈ I, i ≤ x.l) → x.l ∉ I → f I = g I)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) : f I = g I := by
  by_cases hl : x.l ∈ I
  · let J := I.erase x.l
    have hj : ∀ i ∈ J, i ≤ x.l := fun i h => hi i (Finset.mem_erase.mp h).2
    have hz : interior S (f-g) J = 0 := by
      rw [map_sub,Gr.sub_apply,hf J hj,hg J hj,sub_zero]
    rw [interior_apply,Gr.sum_apply,Finset.sum_eq_single_of_mem x.l hs.here] at hz
    · rw [ins_apply,ite_eq_right (Finset.notMem_erase _ _),show insert x.l J = I from
        Finset.insert_erase hl] at hz
      have hz' := congrArg (((-1:ℤ)^(I.filter (· < x.l)).card) • ·) hz
      rw [smul_smul,← pow_add,Even.neg_one_pow ⟨_,rfl⟩,one_smul,smul_zero,Gr.sub_apply] at hz'
      exact sub_eq_zero.mp hz'
    intro i h he'
    have hk : ∀ j ∈ insert i J, j ≤ x.l := by
      intro j h'
      rcases Finset.mem_insert.mp h' with rfl|h'
      · exact hs.old _ h
      exact hj _ h'
    rw [ins_apply,Gr.sub_apply,he _ hk (by simp [J,Ne.symm he']),sub_self,smul_zero,ite_self]
  exact he _ hi hl

end Bost.An.Ops.Node
