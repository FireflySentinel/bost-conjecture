module

public import Bost.An.Rows.Head
public import Bost.An.Rows.MapR
public import Bost.An.Ops.Integrand

@[expose] public section

noncomputable section
namespace Bost.An.Rows
open Gr Ops Kernel
variable {H : Type} [Group H] (C : Conn H) {b : ℤ → H} {v w : ℤ → ℝ} {m : ℕ}
  {S I J : Finset ℤ}

def pureR (C : Conn H) (m : ℕ) (I J : Finset ℤ) (b : ℤ → H) (v : ℤ → ℝ) :=
  C.z b 0 m v * entry (R C b v m 0) m I J

theorem interior_r (hb : Tame b) (hs : hb.toFinset ⊆ S)
    (ht : ∀ i, 0 ≤ i → i ≤ (m:ℤ) → i ∈ S) (v : ℤ → ℝ) :
    interior S (R C b v m 0) = 0 := by
  have hw (n : ℕ) (l : ℤ) (hl : 0 ≤ l) (hm : l+n ≤ m) :
      interior S (W C b v n l) = 0 :=
    interior_W C hb hs v n l (fun i hi he => ht i (by omega) (by omega))
  rw [R,map_neg,map_add,map_zsmul,interior_mul,hw m 0 le_rfl (by omega),dcut,
    Node.interior_smul,map_sub,interior_dv,interior_dv,ite_eq_left (ht _ (by omega) (by omega)),
    ite_eq_left (ht _ (by omega) (by omega)),map_sum,Finset.sum_eq_zero]
  · simp
  intro i hi
  have := Finset.mem_range.mp hi
  rw [map_zsmul,Node.interior_smul,interior_mul,hw i 0 le_rfl (by omega),
    hw (m-i) (0+i) (by omega) (by omega)]
  simp

theorem pureR_zero (hb : Tame b) (hj : J ∈ choices m) (i : ℤ) (hi : i ∈ I)
    (hi' : i < 0) (he : b i = b (i+1)) (v : ℤ → ℝ) :
    pureR C m I J b v = 0 := by
  let S := hb.toFinset ∪ Finset.Icc 0 (m:ℤ)
  have hn : i ∉ S := by
    intro h; rcases Finset.mem_union.mp h with ha|ha
    · exact (hb.mem_toFinset.mp ha) he
    exact hi'.not_ge (Finset.mem_Icc.mp ha).1
  let a := R C b v m 0 * terminal m J
  have h (U : Finset ℤ) (hu : S ⊆ U) : interior U a = 0 := by
    have ht (j : ℤ) (hl : 0 ≤ j) (hr : j ≤ m) : j ∈ U :=
      hu (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hl,hr⟩))
    have ht' : J ⊆ U := by
      intro j hj'
      obtain ⟨hl,hr⟩ := Finset.mem_Ioo.mp (mem_choices.mp hj hj')
      exact ht j hl.le hr.le
    unfold a
    rw [interior_mul,interior_r C hb
      (fun _ hk => hu (Finset.mem_union_left _ hk)) ht,interior_terminal (ht _ (by omega) le_rfl) ht']
    simp
  have hz : ins i a = 0 := by
    have hh := h (insert i S) (Finset.subset_insert _ _)
    rw [interior_apply,Finset.sum_insert hn,← interior_apply,h S (Finset.Subset.refl _),add_zero] at hh
    exact hh
  let U := I ∪ future m
  have hm : i ∈ U := Finset.mem_union_left _ hi
  have h' := congrArg (fun f : Gr ℝ => f (U.erase i)) hz
  change ins i a (U.erase i) = 0 at h'
  rw [ins_apply,ite_eq_right (Finset.notMem_erase _ _),Finset.insert_erase hm] at h'
  have hh := congrArg (((-1:ℤ)^(U.filter (· < i)).card) • ·) h'
  rw [smul_smul,← pow_add,Even.neg_one_pow ⟨_,rfl⟩,one_smul,smul_zero] at hh
  unfold pureR entry
  rw [show (R C b v m 0 * terminal m J) (I ∪ future m) = 0 from hh,mul_zero,mul_zero]

end Bost.An.Rows
