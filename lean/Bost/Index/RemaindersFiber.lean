module

public import Bost.Index.RemaindersSimplex

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.VectorMeasure Function Set
open scoped NNReal ENNReal

namespace Bost.Index

open Bost.An Bost.An.Gr

section Fiber

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def fiberM (k j : ℤ) (B : ℝ) (F : (ℤ → ℝ) → Gr A) (w : ℤ → ℝ) : Gr A :=
  ⟨fun J => ∫ t in w k..B, F (update w j t) (insert j J)⟩

omit [CompleteSpace A] in
theorem cont_update {f : (ℤ → ℝ) → A} (hf : CD 0 f) (i : ℤ) (v : ℤ → ℝ) :
    Continuous fun t => f (update v i t) := by
  refine contDiff_zero.1 (hf.contDiff_comp (γ := fun t : ℝ => update v i t) {i} v ?_ ?_)
  · intro x j hj; exact update_of_ne (by simpa using hj) _ _
  · intro j _
    by_cases h : j = i
    · subst j; simp only [update_self]; exact contDiff_id
    · simp only [update_of_ne h]; exact contDiff_const

omit [CompleteSpace A] in
theorem gcd0_fiberM {k j : ℤ} (B : ℝ) {F : (ℤ → ℝ) → Gr A} (hF : GCD 0 F) :
    GCD 0 (fiberM k j B F) := by
  intro I S v
  rw [contDiff_zero]
  let γ : (S → ℝ) × ℝ → ℤ → ℝ := fun p => update (updateFinset v S p.1) j p.2
  have hγ : ContDiff ℝ 0 fun p => F (γ p) (insert j I) := by
    refine (hF (insert j I)).contDiff_comp (γ := γ) (insert j S) v ?_ ?_
    · intro p i hi
      simp only [Finset.mem_insert, not_or] at hi
      simp only [γ, update_of_ne hi.1, updateFinset, hi.2, dite_false]
    · intro i _
      by_cases h : i = j
      · subst i; simp only [γ, update_self]; exact contDiff_snd
      · simp only [γ, update_of_ne h]
        exact (contDiff_updateFinset_apply S v i).comp contDiff_fst
  have hc : Continuous fun x : S → ℝ => ∫ t in B..updateFinset v S x k,
      F (update (updateFinset v S x) j t) (insert j I) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x t => F (update (updateFinset v S x) j t) (insert j I)) (contDiff_zero.1 hγ)
      (contDiff_zero.1 (contDiff_updateFinset_apply S v k))
  refine hc.neg.congr fun x => ?_
  simp only [fiberM, Gr.mk_apply]
  rw [intervalIntegral.integral_symm]
  rfl

omit [CompleteSpace A] in
theorem hasSum_fiberM {k j : ℤ} {B : ℝ} {F : ℕ → (ℤ → ℝ) → Gr A} {F' : (ℤ → ℝ) → Gr A}
    (hF : ∀ n, GCD 0 (F n)) {u : ℕ → ℝ} (hu : Summable u) {w : ℤ → ℝ} (hwB : w k ≤ B)
    (J : Finset ℤ)
    (hb : ∀ n t, t ∈ Ioc (w k) B → ‖F n (update w j t) (insert j J)‖ ≤ u n)
    (hs : ∀ t, t ∈ Ioc (w k) B →
      HasSum (fun n => F n (update w j t) (insert j J)) (F' (update w j t) (insert j J))) :
    HasSum (fun n => fiberM k j B (F n) w J) (fiberM k j B F' w J) := by
  simp only [fiberM, Gr.mk_apply]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => u n)
    (fun n => (cont_update (hF n (insert j J)) j w).aestronglyMeasurable)
    (fun n => ae_of_all _ fun t ht => hb n t (by rwa [uIoc_of_le hwB] at ht))
    (ae_of_all _ fun _ _ => hu) intervalIntegrable_const
    (ae_of_all _ fun t ht => hs t (by rwa [uIoc_of_le hwB] at ht))

theorem Chain.zero_le {m : ℕ} {v w : ℤ → ℝ} (h : Chain m v w) : v 0 ≤ w m := by
  have h0 : w 0 = v 0 := h.1 0 (Or.inl le_rfl)
  rw [← h0]
  have : ∀ i : ℕ, i ≤ m → w 0 ≤ w i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih => exact (ih (by omega)).trans (h.2 i (by omega))
  simpa using this m le_rfl

omit [CompleteSpace A] in
theorem hasSum_simplexRaw {B : ℝ} {v : ℤ → ℝ} (hv : v 0 ≤ B) (m : ℕ) :
    ∀ (F : ℕ → (ℤ → ℝ) → Gr A) (F' : (ℤ → ℝ) → Gr A) (u : ℕ → ℝ),
      (∀ n, GCD 0 (F n)) → Summable u → (∀ n, 0 ≤ u n) →
      (∀ n w I, Chain m v w → w m ≤ B → ‖F n w I‖ ≤ u n) →
      (∀ w I, Chain m v w → w m ≤ B → HasSum (fun n => F n w I) (F' w I)) →
      ∀ J, HasSum (fun n => simplexRaw B m (F n) v J) (simplexRaw B m F' v J) := by
  induction m with
  | zero =>
    intro F F' u _ _ _ _ hs J
    exact hs v J ⟨fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (by simpa using hv)
  | succ m ih =>
    intro F F' u hF hu hu0 hb hs J
    refine ih (fun n => fiberM m ((m + 1 : ℕ) : ℤ) B (F n)) (fiberM m ((m + 1 : ℕ) : ℤ) B F')
      (fun n => u n * (B - v 0)) (fun n => gcd0_fiberM B (hF n)) (hu.mul_right _)
      (fun n => mul_nonneg (hu0 n) (by linarith)) (fun n w I hw hwB => ?_)
      (fun w I hw hwB => ?_) J
    · simp only [fiberM, Gr.mk_apply]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := u n) fun t ht => ?_).trans ?_
      · rw [uIoc_of_le hwB] at ht
        have h := hb n _ (insert ((m + 1 : ℕ) : ℤ) I) (hw.update ht.1.le)
          (by rw [update_self]; exact ht.2)
        exact h
      · rw [abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left (by linarith [hw.zero_le]) (hu0 n)
    · refine hasSum_fiberM hF hu hwB I (fun n t ht => ?_) (fun t ht => ?_)
      · exact hb n _ _ (hw.update ht.1.le) (by rw [update_self]; exact ht.2)
      · exact hs _ _ (hw.update ht.1.le) (by rw [update_self]; exact ht.2)

end Fiber

section Operators

variable {G : Type*} [Group G] {X Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟]

namespace Setting

variable (S : Setting G X Gh 𝒟)

end Setting

end Operators

end Bost.Index
