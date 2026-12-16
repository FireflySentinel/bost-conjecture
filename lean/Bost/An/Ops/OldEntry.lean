import Bost.An.Ops.Smooth
import Bost.An.Ops.Columns

/-! # Differentiating the row variables of an exterior kernel -/
noncomputable section
namespace Bost.An.Kernel
open Gr
variable {H : Type} [Group H] {m : ℕ} {I : Finset ℤ} {i : ℤ}
  {a : (ℤ → ℝ) → Gr ℝ}

theorem old_eq_sum (v : ℤ → ℝ) {J : Finset ℤ} (hJ : J ⊆ I ∪ future m)
    (hI : ∀ j ∈ I, j < 0) :
    oldD 0 a v J = (∑ i ∈ I, dv i * gpd i a v : Gr ℝ) J := by
  have he : J.filter (· < 0) ⊆ I := by
    intro j hj
    obtain ⟨hj,h⟩ := Finset.mem_filter.mp hj
    exact (Finset.mem_union.mp (hJ hj)).resolve_right fun e => (Finset.mem_Ioc.mp e).1.not_ge h.le
  rw [Gr.sum_apply,← Finset.sum_subset he]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [dv_mul_apply,ite_eq_left (Finset.mem_filter.mp hi).1,gpd_apply]
  intro i hi hn
  rw [dv_mul_apply,ite_eq_right (fun e => hn (Finset.mem_filter.mpr ⟨e,hI _ hi⟩))]

theorem old_filter (hi : i < 0) :
    ((I ∪ future m).filter (· < i)) = (I.filter (· < i)) := by
  ext j
  simp only [Finset.mem_filter,Finset.mem_union,future,Finset.mem_Ioc]
  grind

theorem old_erase (hi : i < 0) :
    (I ∪ future m).erase i = I.erase i ∪ future m := by
  ext j
  simp only [Finset.mem_erase,Finset.mem_union,future,Finset.mem_Ioc]
  grind

theorem entry_sign (hi : i ∈ I) :
    (-1:ℝ)^(m*I.card) * (-1:ℝ)^m = (-1:ℝ)^(m*(I.erase i).card) := by
  have h := Finset.card_pos.mpr ⟨i,hi⟩
  rw [show I.card = (I.erase i).card+1 by rw [Finset.card_erase_of_mem hi]; omega,
    Nat.mul_add,Nat.mul_one,pow_add,mul_assoc,← pow_add,Even.neg_one_pow ⟨m,rfl⟩,mul_one]

theorem entry_left (a : ℤ → Gr ℝ) (hI : ∀ j ∈ I, j < 0) (J : Finset ℤ) :
    entry ((-1:ℤ)^m • (∑ i ∈ I, dv i * a i)) m I J =
      ∑ i ∈ I, (-1:ℤ)^(I.filter (· < i)).card • entry (a i) m (I.erase i) J := by
  rw [entry,smul_mul_assoc,Finset.sum_mul,Gr.smul_apply,Gr.sum_apply,Finset.smul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_assoc,dv_mul_apply,ite_eq_left (Finset.mem_union_left _ hi),old_filter (hI i hi),
    old_erase (hI i hi),entry]
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [← mul_assoc,entry_sign hi]
  ring

def dr (C : Conn H) (b : ℤ → H) (v : ℤ → ℝ) (m : ℕ) :=
  (-1:ℤ)^m • (oldD 0 (fun x => R C b x m 0) v + connection C b v m 0 * R C b v m 0)

def part (C : Conn H) (b : ℤ → H) (v : ℤ → ℝ) (m : ℕ) (i : ℤ) :=
  gpd i (fun x => R C b x m 0) v + pd i (C.logZ b 0 m) v • R C b v m 0

theorem entry_dr (C : Conn H) (b : ℤ → H) (v : ℤ → ℝ) (hI : ∀ j ∈ I, j < 0)
    (J : Finset ℤ) :
    entry (dr C b v m) m I J =
      ∑ i ∈ I, (-1:ℤ)^(I.filter (· < i)).card •
        (entry (part C b v m i) m (I.erase i) J +
          C.endpoint b v 0 i * entry (R C b v m 0) m (I.erase i) J) := by
  let A := fun i => part C b v m i + C.endpoint b v 0 i • R C b v m 0
  have e : entry (dr C b v m) m I J = entry ((-1:ℤ)^m • ∑ i ∈ I, dv i * A i) m I J := by
    unfold entry
    congr 1
    refine Gr.mul_congr (fun K hK => ?_) (fun _ _ => rfl)
    rw [dr,Gr.smul_apply,Gr.smul_apply]
    congr 1
    rw [Gr.add_apply,old_eq_sum v hK hI,connection,oneForm_mul_apply,Gr.sum_apply,Gr.sum_apply]
    let q := fun i => if i < (0:ℤ) then C.endpoint b v 0 i + pd i (C.logZ b 0 (0+m)) v else 0
    have hc : (∑ i ∈ K, (-1:ℤ)^(K.filter (· < i)).card • (q i * R C b v m 0 (K.erase i))) =
        ∑ i ∈ I, (-1:ℤ)^(K.filter (· < i)).card •
          (if i ∈ K then q i * R C b v m 0 (K.erase i) else 0) := by
      rw [← Finset.sum_subset (Finset.inter_subset_left (s₁:=K) (s₂:=I)),
        ← Finset.sum_subset (Finset.inter_subset_right (s₁:=K) (s₂:=I))]
      · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_inter.mp hi).1]
      · intro i hi hn
        rw [ite_eq_right (fun e => hn (Finset.mem_inter.mpr ⟨e,hi⟩)),smul_zero]
      intro i hi hn
      have he := (Finset.mem_Ioc.mp ((Finset.mem_union.mp (hK hi)).resolve_left
        (fun e => hn (Finset.mem_inter.mpr ⟨hi,e⟩)))).1
      simp [q,he.not_gt]
    rw [hc,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dv_mul_apply,dv_mul_apply]
    by_cases h : i ∈ K
    · simp only [h,ite_true,q,hI i hi,zero_add,A,part,Gr.add_apply,Gr.smul_apply,smul_eq_mul,
        ← smul_add]
      congr 1
      ring
    simp [h]
  rw [e,entry_left A hI]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [A,entry,add_mul,smul_mul_assoc,Gr.add_apply,Gr.smul_apply,smul_eq_mul]
  rw [mul_add, mul_left_comm _ (C.endpoint b v 0 i)]

end Bost.An.Kernel
