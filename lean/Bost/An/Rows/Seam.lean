module

public import Bost.An.Rows.FaceIntegral

@[expose] public section

noncomputable section
open Function
namespace Bost.An.Ops
open Gr
variable {H : Type*} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {F : State H A} {I J : Finset ℤ}

theorem degen_lifts (hi : ∀ i ∈ I, i ≤ 0) :
    (Reidx.degen 1).lifts I =
    if 0 ∈ I then {I,insert 1 (I.erase 0)} else {I} := by
  let π := Reidx.degen 1
  have he (i : ℤ) (h : i ≤ 0) : π i = i := by simp [π,Reidx.degen_apply,show i < 1 by omega]
  have ha (K : Finset ℤ) (h : ∀ i ∈ K, i ≤ 0) : K.image π = K := by
    rw [Finset.image_congr (g:=id) (fun i e => he i (h i e)),Finset.image_id]
  have hl : I ∈ π.lifts I := Reidx.mem_lifts.mpr ⟨rfl,ha I hi⟩
  have hp : π 1 = 0 := by simp [π,Reidx.degen_apply]
  have hn : 1 ∉ I := fun e => (by decide : ¬(1:ℤ) ≤ 0) (hi _ e)
  have hb : 0 ∈ I → insert 1 (I.erase 0) ∈ π.lifts I := by
    intro h
    rw [Reidx.mem_lifts,Finset.image_insert,ha _ (fun i e => hi _ (Finset.mem_of_mem_erase e)),
      hp,Finset.insert_erase h,Finset.card_insert_of_notMem (by simp [hn]),
      Finset.card_erase_of_mem h,Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0,h⟩)]
    exact ⟨rfl,rfl⟩
  ext J
  change J ∈ π.lifts I ↔ _
  constructor
  · intro hj
    obtain ⟨hc,hm⟩ := Reidx.mem_lifts.mp hj
    have hj' (i : ℤ) (h : i ∈ J) : i ≤ 1 := by
      have h' : π i ≤ 0 := hi _ (by rw [← hm]; exact Finset.mem_image_of_mem _ h)
      simp only [π,Reidx.degen_apply] at h'
      split at h' <;> omega
    by_cases h : 1 ∈ J
    · have hz : 0 ∈ I := by rw [← hm,← hp]; exact Finset.mem_image_of_mem _ h
      rw [ite_eq_left hz,Finset.mem_insert,Finset.mem_singleton]
      right
      have h0 : 0 ∉ J := by
        intro e
        have : (0:ℤ) = 1 := Reidx.injOn_of_mem_lifts hj e h ((he 0 le_rfl).trans hp.symm)
        omega
      have e : insert 0 (J.erase 1) = I := by
        have ht (i : ℤ) (e : i ∈ J.erase 1) : i ≤ 0 := by
          obtain ⟨hne,hh⟩ := Finset.mem_erase.mp e
          have := hj' i hh
          omega
        rw [← ha _ ht,← hp,← Finset.image_insert,Finset.insert_erase h,hm]
      rw [← e,Finset.erase_insert (by simp [h0]),Finset.insert_erase h]
    have ht (i : ℤ) (e : i ∈ J) : i ≤ 0 := by
      have := hj' i e
      have : i ≠ 1 := fun he => h (he ▸ e)
      omega
    rw [ha _ ht] at hm
    subst J
    split <;> simp
  split
  · rename_i h
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl)
    · exact hl
    exact hb h
  simpa using fun h : J = I => h.symm ▸ hl

omit [NormedAlgebra ℝ A] [Group H] in
theorem Faces.seam (h : Faces F) (hs : Supported F) (j : Row H) (g : H) :
    Ops.seam (F.front j.x g) j.v j.I = F j.x g j.v j.I := by
  have he := h (Inserted.last j.x g) g j.v j.hv _ j.old
  have hc : ∀ i, (Reidx.degen 1).comp (Reidx.shift 1) i = collapse 0 i := by
    intro i
    simp only [Reidx.comp_apply,Reidx.shift_apply,Reidx.degen_apply,collapse_apply]
    split_ifs <;> omega
  have hv := (hs (j.x.next g) g).eq (update j.v 1 (j.v 0) ∘ Reidx.shift 1)
    (j.v ∘ collapse 0) (fun i hi => by
      have := (j.x.next g).old hi
      by_cases e : i = 0
      · simp [e]
      simp [collapse_apply,show i < 0 by omega,show i + 1 ≠ 1 by omega])
  rw [pull,← push_ext hc, push_comp,push_apply,degen_lifts j.old] at he
  simp only [Ops.seam,State.front,pull,hv]
  split <;> rename_i hh
  · rw [ite_eq_left hh,Finset.sum_pair (by
      intro e
      have : 1 ∈ j.I := by rw [e]; simp
      exact (by decide : ¬(1:ℤ) ≤ 0) (j.old _ this))] at he
    exact he
  rw [ite_eq_right hh,Finset.sum_singleton] at he
  rw [add_zero]
  exact he

end Bost.An.Ops
