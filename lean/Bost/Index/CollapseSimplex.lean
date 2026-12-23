module

public import Bost.Index.DerivationSimplex
public import Bost.An.Rows.Insertion

@[expose] public section

noncomputable section
open Function MeasureTheory
open scoped Classical

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.Index.Concat

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem collapse_pos_fibre {p j : ℤ} (hp : p ≤ 0) (hj : 0 < j) (i : ℤ) :
    collapse p i = j ↔ i = j := by
  rw [collapse_apply]
  split_ifs <;> omega

omit [CompleteSpace A] in
theorem collapse_step {p : ℤ} (hp : p ≤ 0) (U : ℝ) (m : ℕ)
    {F : (ℤ → ℝ) → Gr A} (hF : GCD 0 F) (v : ℤ → ℝ) {I : Finset ℤ}
    (hI : ∀ i ∈ I, i ≤ (m:ℤ)) :
    pull (collapse p) (step U m F) v I = step U m (pull (collapse p) F) v I := by
  let π := collapse p
  let j : ℤ := ((m+1:ℕ):ℤ)
  have hj₀ : 0 < j := by dsimp [j]; positivity
  have hj (i : ℤ) : π i = j ↔ i = j := collapse_pos_fibre hp hj₀ i
  have hjI : j ∉ I := fun h => by have := hI _ h; dsimp [j] at this; omega
  have hm : (v ∘ π) (m:ℤ) = v m := congrArg v (collapse_of_ge (hp.trans (by positivity)))
  have hup (t : ℝ) : update (v ∘ π) j t = update v j t ∘ π := by
    funext i
    simp only [Function.comp_apply,update_apply,hj i]
  change (∑ J ∈ π.lifts I, ∫ t in (v ∘ π) (m:ℤ)..U, F (update (v ∘ π) j t) (insert j J)) =
    ∫ t in v m..U, push π (F (update v j t ∘ π)) (insert j I)
  simp_rw [push_insert_lifts π hj _ hjI,hm,← hup]
  exact (intervalIntegral.integral_finsetSum fun J _ =>
    (continuous_update (hF (insert j J)) j (v ∘ π)).intervalIntegrable _ _).symm

omit [CompleteSpace A] in
theorem collapse_simplexRaw {p : ℤ} (hp : p ≤ 0) (U : ℝ) {v : ℤ → ℝ} {I : Finset ℤ}
    (hI : ∀ i ∈ I, i ≤ 0) (m : ℕ) {F : (ℤ → ℝ) → Gr A} (hF : GCD 0 F) :
    pull (collapse p) (simplexRaw U m F) v I =
      simplexRaw U m (pull (collapse p) F) v I := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    change pull (collapse p) (simplexRaw U m (step U m F)) v I =
      simplexRaw U m (step U m (pull (collapse p) F)) v I
    rw [ih (gcd_step hF U m)]
    exact simplexRaw_congr_low hI m _ _ fun w J hJ => collapse_step hp U m hF w hJ

omit [CompleteSpace A] in
theorem collapse_simplex {p : ℤ} (hp : p ≤ 0) (U : ℝ) {v : ℤ → ℝ} {I : Finset ℤ}
    (hI : ∀ i ∈ I, i ≤ 0) (m : ℕ) {F : (ℤ → ℝ) → Gr A} (hF : GCD 0 F) :
    pull (collapse p) (simplex U m F) v I = simplex U m (pull (collapse p) F) v I := by
  have h := collapse_simplexRaw hp U (v := v) hI m hF
  simp only [simplex,pull,push_apply,Gr.mk_apply] at h ⊢
  rw [← h,Finset.smul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [(Reidx.mem_lifts.mp hJ).1]

omit [CompleteSpace A] in
theorem simplex_clockPast {B : ℝ} {m : ℕ} {F : (ℤ → ℝ) → Gr A}
    (hF : LowEq m F) : LowEq 0 (fun v => simplex (v 0+B) m F v) := by
  have hr (U : ℝ) : ∀ (m : ℕ) {F : (ℤ → ℝ) → Gr A}, LowEq m F → LowEq 0 (simplexRaw U m F) := by
    intro m
    induction m with
    | zero => intro _ h; exact h
    | succ m ih =>
      intro F h
      change LowEq 0 (simplexRaw U m (step U m F))
      exact ih (lowEq_step h)
  intro v w h
  have he := hr (v 0+B) m hF v w h
  simp only [← h 0 le_rfl,simplex,he]

end Bost.Index
