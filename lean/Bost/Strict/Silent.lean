module

public import Bost.Strict.Pack

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc

open scoped Matrix.Norms.Operator
def Silent (i : Slots ι) (A : Mat 𝕜 G (Slots ι)) :=
  ∀ j, A i j = 0 ∧ A j i = 0

namespace Silent
variable {i : Slots ι} {A D : Mat 𝕜 G (Slots ι)}
omit [Fintype ι] [DecidableEq ι] in
theorem zero (i : Slots ι) : Silent i (0 : Mat 𝕜 G (Slots ι)) := fun _ => ⟨rfl,rfl⟩
omit [Fintype ι] [DecidableEq ι] in
theorem add (h : Silent i A) (k : Silent i D) : Silent i (A+D) :=
  fun j => by simp [Matrix.add_apply,(h j).1,(h j).2,(k j).1,(k j).2]
omit [Fintype ι] [DecidableEq ι] in
theorem sub (h : Silent i A) (k : Silent i D) : Silent i (A-D) :=
  fun j => by simp [Matrix.sub_apply,(h j).1,(h j).2,(k j).1,(k j).2]
omit [DecidableEq ι] in
theorem mul (h : Silent i A) (k : Silent i D) : Silent i (A*D) :=
  fun j => by simp [Matrix.mul_apply,fun z => (h z).1,fun z => (k z).2]
theorem left (h : Silent i A) : Silent i (base ι _ * A) := by
  intro j
  constructor
  · rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by
      by_cases e : i = k
      · rw [← e,(h j).1,mul_zero]
      · rw [base_off e,zero_mul]
  · simp [Matrix.mul_apply,fun z => (h z).2]
theorem right (h : Silent i A) : Silent i (A * base ι _) := by
  intro j
  constructor
  · simp [Matrix.mul_apply,fun z => (h z).1]
  · rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by
      by_cases e : k = i
      · rw [e,(h j).2,zero_mul]
      · rw [base_off e,mul_zero]
theorem series (h : Silent i A) : Silent i (hT A) := by
  have hp (n : ℕ) : Silent i (A ^ (n+1)) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ]; exact ih.mul h
  have ht (n : ℕ) : Silent i (tc n • A ^ n) := by
    cases n with
    | zero => rw [tc_zero,zero_smul]; exact zero _
    | succ n =>
      intro j
      simp [Matrix.smul_apply,(hp n j).1,(hp n j).2]
  unfold hT
  by_cases hs : Summable (fun n => tc n • A ^ n)
  · have hc : IsClosed {p : Mat 𝕜 G (Slots ι) | Silent i p} := by
      simp only [Silent,Set.ofPred_forall,Set.ofPred_and]
      exact isClosed_iInter fun j => (isClosed_eq (continuous_id.matrix_elem _ _) continuous_const).inter
        (isClosed_eq (continuous_id.matrix_elem _ _) continuous_const)
    apply hc.mem_of_tendsto hs.hasSum
    apply Filter.Eventually.of_forall
    intro s
    change Silent i (∑ n ∈ s, tc n • A ^ n)
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact zero _
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact (ht a).add ih
  · exact (congrArg (Silent i) (tsum_eq_zero_of_not_summable hs)).mpr (zero _)

theorem fix (h : Silent i (A - base ι _)) : Silent i (idemFix A - base ι _) := by
  have hm := h.left.add (h.right.add (h.mul h))
  have he : A*A - base ι _ = base ι _ * (A - base ι _) +
      ((A - base ι _) * base ι _ + (A - base ι _) * (A - base ι _)) := by
    simp only [mul_sub,sub_mul,base_mul]
    abel
  rw [← he] at hm
  have hb : Silent i (A - A*A) := by simpa only [sub_sub_sub_cancel_right] using h.sub hm
  have hs := hb.series
  have hh : Silent i (A*hT (A-A*A)) := by
    simpa [sub_mul] using (h.mul hs).add hs.left
  rw [idemFix_eq,add_sub_right_comm]
  exact h.add ((hh.add hh).sub hs)
end Silent

omit [Fintype ι] in
theorem not_used_iff {p : Mat 𝕜 G (Slots ι)} {i : Slots ι} :
    ¬ Used p i ↔ Silent i (p - base ι _) := by
  simp [Used,Silent,Matrix.sub_apply,sub_eq_zero]

end Bost.Strict
