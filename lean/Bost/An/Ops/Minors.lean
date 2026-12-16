import Bost.An.Ops.Columns

/-! # Minors for the change to terminal relative coordinates -/
noncomputable section
namespace Bost.An.Kernel
open Gr

private theorem terminal_aux (m : ℤ) (L : List ℤ) (hL : L.Nodup) (hm : m ∉ L)
    (I : Finset ℤ) :
    let a : Gr ℝ := (L.map fun j => dv j - dv m).prod
    a I ≠ 0 → I ⊆ insert m L.toFinset ∧ I.card = L.length ∧ |a I| = 1 := by
  induction L generalizing I with
  | nil =>
    simp only [List.map_nil,List.prod_nil,one_apply]
    split
    · subst I; simp
    simp
  | cons j L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.mem_cons,not_or] at hm
    let a : Gr ℝ := (L.map fun j => dv j - dv m).prod
    have hz (T : Finset ℤ) (hj : j ∈ T) : a T = 0 := by
      by_contra h
      have := (ih hL.2 hm.2 T h).1 hj
      simp [(Ne.symm hm.1),hL.1] at this
    have ht (i : ℤ) (hi : i ∈ I) (ha : a (I.erase i) ≠ 0) :
        I ⊆ insert m (insert j L.toFinset) ∧ I.card = L.length+1 ∧ |a (I.erase i)| = 1
        ∨ i ≠ m ∧ i ≠ j := by
      obtain ⟨hs,hc,hw⟩ := ih hL.2 hm.2 _ ha
      by_cases hx : i ≠ m ∧ i ≠ j
      · exact Or.inr hx
      left
      refine ⟨?_,by rw [Finset.card_erase_of_mem hi] at hc; have := Finset.card_pos.mpr ⟨i,hi⟩; omega, hw⟩
      intro k hk
      by_cases hki : k = i
      · subst k; simp; tauto
      have := hs (Finset.mem_erase.mpr ⟨hki,hk⟩)
      simp only [Finset.mem_insert] at this ⊢
      tauto
    simp only [List.map_cons,List.prod_cons,sub_mul,Gr.sub_apply,dv_mul_apply,List.toFinset_cons,
      List.length_cons]
    change ((if j ∈ I then _ • a (I.erase j) else 0) -
      (if m ∈ I then _ • a (I.erase m) else 0)) ≠ 0 → _
    by_cases hj : j ∈ I
    · have h₀ := hz (I.erase m) (Finset.mem_erase.mpr ⟨(Ne.symm hm.1),hj⟩)
      rw [ite_eq_left hj,h₀,smul_zero,ite_self,sub_zero]
      intro h
      have hne : a (I.erase j) ≠ 0 := fun e => h (by rw [e,smul_zero])
      obtain ⟨hs,hc,ha⟩ := (ht j hj hne).resolve_right (by simp)
      refine ⟨hs,hc,?_⟩
      simpa [zsmul_eq_mul,abs_mul,abs_pow,a] using ha
    · rw [ite_eq_right hj,zero_sub]
      split_ifs with hh
      · intro h
        have hne : a (I.erase m) ≠ 0 := fun e => h (by rw [e,smul_zero,neg_zero])
        obtain ⟨hs,hc,ha⟩ := (ht m hh hne).resolve_right (by simp)
        refine ⟨hs,hc,?_⟩
        simpa [zsmul_eq_mul,abs_mul,abs_pow,a] using ha
      simp

theorem terminal_minor (m : ℤ) {J I : Finset ℤ} (hm : m ∉ J)
    (h : terminal m J I ≠ 0) :
    I ⊆ insert m J ∧ I.card = J.card ∧ |terminal m J I| = 1 := by
  simpa [terminal] using terminal_aux m (J.sort (· ≤ ·)) (Finset.sort_nodup _ _)
    (by simpa using hm) I h

def choices (m : ℤ) (J : Finset ℤ) := (insert m J).powersetCard J.card

theorem choices_card (m : ℤ) {J : Finset ℤ} (hm : m ∉ J) :
    (choices m J).card = J.card+1 := by
  rw [choices,Finset.card_powersetCard,Finset.card_insert_of_notMem hm,Nat.choose_succ_self_right]

theorem entry_le (a : Gr ℝ) (m : ℕ) (I : Finset ℤ) {J : Finset ℤ}
    (hj : J ⊆ Finset.Ioo 0 (m:ℤ)) (hm : 0 < m) (hi : ∀ i ∈ I, i < 0) :
    |entry a m I J| ≤ ∑ K ∈ choices m J, |a (I ∪ (future m \ K))| := by
  let T := I ∪ future m
  have h₀ : (m:ℤ) ∉ J := fun h => lt_irrefl _ (Finset.mem_Ioo.mp (hj h)).2
  have hs : insert (m:ℤ) J ⊆ future m := by
    intro j h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.mem_Ioc.mpr ⟨by omega,le_rfl⟩
    exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioo.mp (hj h)).1,(Finset.mem_Ioo.mp (hj h)).2.le⟩
  let F := fun K : Finset ℤ => (-1:ℤ)^inv (T \ K) K • (a (T \ K) * terminal m J K)
  have he : (a * terminal m J) T = ∑ K ∈ T.powerset, F K := by
    rw [Gr.mul_apply]
    refine Finset.sum_nbij' (fun K => T \ K) (fun K => T \ K) ?_ ?_ ?_ ?_ ?_
    · intro K _; simp
    · intro K _; simp
    · intro K h; simpa using Finset.mem_powerset.mp h
    · intro K h; simpa using Finset.mem_powerset.mp h
    · intro K h
      have hk : T \ (T \ K) = K := by simpa using Finset.mem_powerset.mp h
      simp only [F,hk]
  have hsub : choices m J ⊆ T.powerset := fun K h => Finset.mem_powerset.mpr
    ((Finset.mem_powersetCard.mp h).1.trans (hs.trans Finset.subset_union_right))
  have hz : ∀ K ∈ T.powerset, K ∉ choices m J → F K = 0 := by
    intro K _ hk
    have ht : terminal m J K = 0 := by
      by_contra ht
      have h := terminal_minor m h₀ ht
      exact hk (Finset.mem_powersetCard.mpr ⟨h.1,h.2.1⟩)
    simp [F,ht]
  rw [entry,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,he,← Finset.sum_subset hsub hz]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun K hk => ?_)
  by_cases hn : terminal m J K = 0
  · simp [F,hn]
  have ht := terminal_minor m h₀ hn
  have heq : T \ K = I ∪ (future m \ K) := by
    ext j
    simp only [T,Finset.mem_sdiff,Finset.mem_union]
    have hd (h : j ∈ I) (h' : j ∈ K) := lt_asymm (hi j h) (Finset.mem_Ioc.mp (hs (ht.1 h'))).1
    tauto
  simp [F,zsmul_eq_mul,abs_mul,abs_pow,ht.2.2,heq]

end Bost.An.Kernel
