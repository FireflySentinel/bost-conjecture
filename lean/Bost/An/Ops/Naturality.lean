import Bost.An.Ops.Transport

/-! # Pullback along reindexings of step paths -/
noncomputable section
open Function
namespace Bost.An.Conn
open Gr
variable {H : Type} [Group H] (C : Conn H)
variable {b b' : ℤ → H} {π : Reidx}

structure Compatible (b b' : ℤ → H) (π : Reidx) : Prop where
  tame : Tame b
  tame' : Tame b'
  coeff : ∀ v s j, (∑ i ∈ π.fib j, C.a (v ∘ π) b' s i) = C.a v b s j

theorem shift_compatible (hb : Tame b) (m : ℤ) (g : H) :
    C.Compatible b (fun i => g * b (i+m)) (Reidx.shift m) := by
  refine ⟨hb, ?_, ?_⟩
  · refine (hb.preimage (add_left_injective m).injOn).subset ?_
    intro j hj h
    apply hj
    change g * b (j+m) = g * b (j+1+m)
    rw [add_right_comm j 1 m, h]
  · intro v s j
    change (∑ i ∈ ({j-m} : Finset ℤ), C.a (fun k => v (k+m))
      (fun k => g * b (k+m)) s i) = C.a v b s j
    rw [Finset.sum_singleton, C.left, C.shift, sub_add_cancel]

theorem face_compatible (hb : Tame b) (k : ℤ) (g : H) :
    C.Compatible b (insB k g b) (Reidx.degen k) := by
  refine ⟨hb, ?_, ?_⟩
  · refine ((hb.union (hb.image (fun j => j+1))).union (Set.finite_Icc (k-1) k)).subset ?_
    intro j hj
    simp only [Set.mem_union,Set.mem_Icc,Set.mem_image,Set.mem_ofPred_eq] at *
    rcases lt_or_ge j (k-1) with h | h
    · left; left
      simpa [insB,show j < k by omega, show j+1 < k by omega] using hj
    rcases le_or_gt j k with h' | h'
    · exact Or.inr ⟨h,h'⟩
    left; right
    refine ⟨j-1,?_,by omega⟩
    simp only [insB, ite_eq_right (show ¬j < k by omega), ite_eq_right (show ¬j = k by omega),
      ite_eq_right (show ¬j+1 < k by omega), ite_eq_right (show ¬j+1 = k by omega)] at hj
    simpa using hj
  · intro v s j
    have he : v ∘ (Reidx.degen k) = insV k v := by
      funext t
      simp only [comp_apply, Reidx.degen_apply, insV]
      split <;> rfl
    rw [he]
    change (∑ i ∈ (if j < k then {j} else ∅) ∪ (if k ≤ j+1 then {j+1} else ∅),
      C.a (insV k v) (insB k g b) s i) = C.a v b s j
    rcases lt_trichotomy j (k-1) with h | h | h
    · simp [show j < k by omega,show ¬k ≤ j+1 by omega,C.face_lt v b s k g j hb h]
    · subst j
      simp [show k-1 < k by omega, Finset.sum_pair (show k-1 ≠ k by omega), C.face_eq v b s k g hb]
    · simp [show ¬j < k by omega,show k ≤ j+1 by omega,C.face_gt v b s k g (j+1) hb (by omega)]

namespace Compatible
variable {C} (h : C.Compatible b b' π)
include h

theorem theta (v : ℤ → ℝ) (s : ℝ) : C.theta (v ∘ π) b' s = C.theta v b s := by
  let S := h.tame.toFinset ∪ h.tame'.toFinset.image π
  have ha : (∑ᶠ i, C.a (v ∘ π) b' s i) = ∑ i ∈ S.biUnion π.fib, C.a (v ∘ π) b' s i := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    have hi' := h.tame'.mem_toFinset.mpr (show b' i ≠ b' (i+1) from fun he => hi (C.jump _ _ _ _ he))
    exact Finset.mem_biUnion.mpr ⟨π i,Finset.mem_union_right _ (Finset.mem_image_of_mem π hi'),
      (π.mem_fib _ _).mpr rfl⟩
  have hb : (∑ᶠ i, C.a v b s i) = ∑ i ∈ S, C.a v b s i := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    exact Finset.mem_union_left _ (h.tame.mem_toFinset.mpr (fun he => hi (C.jump _ _ _ _ he)))
  unfold Conn.theta
  rw [ha,hb,Finset.sum_biUnion]
  · simp_rw [h.coeff]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun k h₁ h₂ =>
      hij (((π.mem_fib _ _).mp h₁).symm.trans ((π.mem_fib _ _).mp h₂))

theorem logZ (v : ℤ → ℝ) (l r : ℤ) :
    C.logZ b' l r (v ∘ π) = C.logZ b (π l) (π r) v := by
  simp only [Conn.logZ,h.theta,comp_apply]

theorem z (v : ℤ → ℝ) (l r : ℤ) :
    C.z b' l r (v ∘ π) = C.z b (π l) (π r) v := by rw [Conn.z, h.logZ, Conn.z]

theorem form (l : ℤ) : pull π (C.form b' l) = C.form b (π l) := by
  funext v
  rw [pull,Conn.form,Conn.form,push_oneForm]
  congr 1
  funext j
  simp only [endpoint,Finset.sum_add_distrib,h.coeff,h.theta,Finset.sum_ite_eq,π.mem_fib,comp_apply]

theorem omega (l : ℤ) : pull π (C.omega b' l) = C.omega b (π l) := by
  funext v
  rw [Conn.omega, ← d_pull ((C.gcd_form h.tame' l).of_le (by simp)),h.form]
  rfl

theorem y (l r : ℤ) : pull π (C.y b' l r) = C.y b (π l) (π r) := by
  have hs : pull π (fun v => scalar (C.logZ b' l r v)) =
      fun v => scalar (C.logZ b (π l) (π r) v) := by
    funext v; rw [pull, push_scalar,h.logZ]
  funext v
  rw [pull, C.y_eq h.tame', map_sub,map_sub, C.y_eq h.tame]
  change pull π (C.form b' r) v - pull π (C.form b' l) v -
    pull π (d (fun v => scalar (C.logZ b' l r v))) v = _
  rw [h.form, h.form, ← d_pull (GCD.scalar ((C.cd_logZ h.tame' l r).of_le (by simp))),hs]

end Compatible
end Bost.An.Conn
