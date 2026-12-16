import Bost.An.Ops.Reset

/-! # Relative coordinate forms commute with insertion of a cut -/
noncomputable section
namespace Bost.An.Kernel
open Gr

private theorem repeated (l : List ℤ) (h : ¬l.Nodup) :
    ((l.map fun i => dv i - dv 0).prod : Gr ℝ) = 0 := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [List.nodup_cons] at h
    by_cases hi : i ∈ l
    · obtain ⟨a,b,e⟩ := List.append_of_mem hi
      have ho : bar (dv i - dv 0 : Gr ℝ) = -(dv i - dv 0) := by simp; abel
      rw [e,List.map_cons,List.map_append,List.map_cons,List.prod_cons,
        List.prod_append,List.prod_cons,← mul_assoc,odd_mul (Central.of_comm _) ho,
        mul_assoc,← mul_assoc (dv i - dv 0),odd_sq (Central.of_comm _) ho,
        zero_mul,mul_zero]
    simp [ih (fun hn => h ⟨hi,hn⟩)]

theorem push_terminal (π : Reidx) (hπ : π 0 = 0) (J : Finset ℤ) :
    push π (terminal 0 J) =
      if (J.image π).card = J.card ∧ 0 ∉ J.image π then terminal 0 (J.image π) else 0 := by
  let l := (J.sort (· ≤ ·)).map π
  have ht : l.toFinset = J.image π := by ext; simp [l]
  have hl : l.length = J.card := by simp [l]
  have he : push π (terminal 0 J) = ((l.map fun i => dv i - dv 0).prod : Gr ℝ) := by
    rw [terminal,map_list_prod]
    simp [l,List.map_map,hπ,Function.comp_def]
  rw [he,← ht,← hl]
  split
  · rename_i h
    have hn : l.Nodup := List.nodup_iff_length_dedup_eq.mpr ((List.card_toFinset l).symm.trans h.1)
    have hp : l.Pairwise (· ≤ ·) :=
      List.pairwise_map.mpr ((J.pairwise_sort (· ≤ ·)).imp (fun h => π.mono h))
    rw [terminal, (List.toFinset_sort _ hn).mpr hp]
  rename_i h
  by_cases hd : l.Nodup
  · have hm : 0 ∈ l := by
      by_contra hm
      exact h ⟨List.toFinset_card_of_nodup hd,by simpa using hm⟩
    obtain ⟨a,b,e⟩ := List.append_of_mem hm
    rw [e,List.map_append,List.map_cons,List.prod_append,List.prod_cons,sub_self,
      zero_mul,mul_zero]
  exact repeated l hd

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

def pack (s : Finset ℤ) (u : Finset ℤ → A) (I : Finset ℤ) :=
  ∑ J ∈ (s.erase 0).powerset, terminal 0 J I • u J

theorem pack_push (π : Reidx) (hπ : π 0 = 0) (s : Finset ℤ)
    (u : Finset ℤ → A) (I : Finset ℤ) :
    (∑ X ∈ π.lifts I, pack (s.biUnion π.fib) u X) =
    pack s (fun K => ∑ J ∈ π.lifts K, u J) I := by
  let T := ((s.biUnion π.fib).erase 0).powerset
  let S := (s.erase 0).powerset
  have hl (K : Finset ℤ) (hK : K ∈ S) : π.lifts K ⊆ T := by
    intro J hJ
    apply Finset.mem_powerset.mpr
    intro j hj
    have he : π j ∈ K := by rw [← (Reidx.mem_lifts.mp hJ).2]; exact Finset.mem_image_of_mem _ hj
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp (Finset.mem_powerset.mp hK he)
    exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hπ),
      Finset.mem_biUnion.mpr ⟨_,hm,(π.mem_fib _ _).mpr rfl⟩⟩
  have hsum (K : Finset ℤ) (hK : K ∈ S) :
      terminal 0 K I • (∑ J ∈ π.lifts K, u J) =
      ∑ J ∈ T, if J ∈ π.lifts K then terminal 0 K I • u J else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (hl K hK),
      Finset.smul_sum]
  unfold pack
  rw [Finset.sum_congr (s₁:=S) rfl hsum,Finset.sum_comm,Finset.sum_comm (s:=S)]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [← Finset.sum_smul,← push_apply,push_terminal π hπ]
  have hj := Finset.mem_powerset.mp hJ
  have hm : J.image π ⊆ s := by
    intro k hk
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp (Finset.mem_of_mem_erase (hj hj'))
    exact ((π.mem_fib _ _).mp h).symm ▸ hi
  split
  · rename_i h
    have hk : J.image π ∈ S := Finset.mem_powerset.mpr
      (fun i hi => Finset.mem_erase.mpr ⟨fun e => h.2 (e ▸ hi),hm hi⟩)
    rw [Finset.sum_eq_single_of_mem _ hk,ite_eq_left (Reidx.mem_lifts.mpr ⟨h.1.symm,rfl⟩)]
    intro K _ hn
    exact ite_eq_right fun e => hn (Reidx.mem_lifts.mp e).2.symm
  rename_i h
  rw [Gr.zero_apply,zero_smul]
  symm
  refine Finset.sum_eq_zero fun K hk => ite_eq_right fun e => ?_
  obtain ⟨hc,rfl⟩ := Reidx.mem_lifts.mp e
  exact h ⟨hc.symm,fun he => Finset.notMem_erase _ _ (Finset.mem_powerset.mp hk he)⟩

end Bost.An.Kernel
