module

public import Bost.Amenable.HigsonKasparovAdaptedOperator

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H]

theorem finiteProjection_self (i : ℕ) (x : H) (hx : x ∈ denseFiniteSpan H i) :
    finiteProjection H i x = x := (denseFiniteSpan H i).starProjection_eq_self_iff.mpr hx

theorem finiteProjection_small_large (i j : ℕ) (h : i ≤ j) :
    finiteProjection H i * finiteProjection H j = finiteProjection H i :=
  Submodule.starProjection_comp_starProjection_of_le (denseFiniteSpan_mono H h)

theorem finiteProjection_large_small (i j : ℕ) (h : i ≤ j) :
    finiteProjection H j * finiteProjection H i = finiteProjection H i := by
  apply ContinuousLinearMap.ext
  intro x
  exact finiteProjection_self H j _ (denseFiniteSpan_mono H h ((denseFiniteSpan H i).orthogonalProjectionOnto x).property)

theorem finiteProjection_mul (i j : ℕ) :
    finiteProjection H i * finiteProjection H j = finiteProjection H (min i j) := by
  rcases le_total i j with h | h
  · rw [min_eq_left h,finiteProjection_small_large H i j h]
  · rw [min_eq_right h,finiteProjection_large_small H j i h]

theorem finiteProjection_zero : finiteProjection H 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  have hx : finiteProjection H 0 x ∈ denseFiniteSpan H 0 :=
    ((denseFiniteSpan H 0).orthogonalProjectionOnto x).property
  rw [denseFiniteSpan_zero,Submodule.mem_bot] at hx
  exact hx

variable (n : ℕ → ℕ)

def adaptedBlock (j : ℕ) : H →L[ℝ] H :=
  finiteProjection H (n (j+1)) - finiteProjection H (n j)

theorem adaptedBlock_telescope (N : ℕ) (hn : n 0 = 0) :
    ∑ j ∈ Finset.range N, adaptedBlock H n j = finiteProjection H (n N) := by
  induction N with
  | zero => rw [Finset.range_zero,Finset.sum_empty,hn,finiteProjection_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,adaptedBlock]
    abel

theorem finiteProjection_adaptedBlock (hn : Monotone n) (i j : ℕ) :
    finiteProjection H (n (i+1)) * adaptedBlock H n j =
      if j ≤ i then adaptedBlock H n j else 0 := by
  rw [adaptedBlock,mul_sub]
  by_cases h : j ≤ i
  · rw [ite_eq_left h,finiteProjection_large_small H _ _ (hn (Nat.succ_le_succ h)),
      finiteProjection_large_small H _ _ (hn (h.trans i.le_succ))]
  · have h' : i+1 ≤ j := by omega
    rw [ite_eq_right h,finiteProjection_small_large H _ _ (hn (h'.trans j.le_succ)),
      finiteProjection_small_large H _ _ (hn h'),sub_self]

theorem adaptedBlock_self (hn : Monotone n) (j : ℕ) :
    adaptedBlock H n j * adaptedBlock H n j = adaptedBlock H n j := by
  nth_rw 1 [adaptedBlock]
  rw [sub_mul,finiteProjection_adaptedBlock H n hn j j,ite_eq_left (le_refl j)]
  have h : finiteProjection H (n j) * adaptedBlock H n j = 0 := by
    rw [adaptedBlock,mul_sub,finiteProjection_small_large H _ _ (hn j.le_succ),
      finiteProjection_small_large H _ _ le_rfl,sub_self]
  rw [h,sub_zero]

variable [CompleteSpace H]

theorem adaptedBlock_symmetric (j : ℕ) : IsSelfAdjoint (adaptedBlock H n j) :=
  (finiteProjection_star H _).sub (finiteProjection_star H _)

theorem adaptedBlock_orthogonal (hn : Monotone n) {i j : ℕ} (h : i ≠ j) :
    adaptedBlock H n i * adaptedBlock H n j = 0 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · nth_rw 1 [adaptedBlock]
    rw [sub_mul]
    have h₁ : finiteProjection H (n (i+1)) * adaptedBlock H n j = 0 := by
      rw [finiteProjection_adaptedBlock H n hn,ite_eq_right (not_le_of_gt hlt)]
    have h₂ : finiteProjection H (n i) * adaptedBlock H n j = 0 := by
      rw [adaptedBlock,mul_sub,finiteProjection_small_large H _ _ (hn (hlt.le.trans j.le_succ)),
        finiteProjection_small_large H _ _ (hn hlt.le),sub_self]
    rw [h₁,h₂,sub_zero]
  · have he : adaptedBlock H n j * adaptedBlock H n i = 0 := by
      nth_rw 1 [adaptedBlock]
      rw [sub_mul]
      have h₁ : finiteProjection H (n (j+1)) * adaptedBlock H n i = 0 := by
        rw [finiteProjection_adaptedBlock H n hn,ite_eq_right (not_le_of_gt hgt)]
      have h₂ : finiteProjection H (n j) * adaptedBlock H n i = 0 := by
        rw [adaptedBlock,mul_sub,finiteProjection_small_large H _ _ (hn (hgt.le.trans i.le_succ)),
          finiteProjection_small_large H _ _ (hn hgt.le),sub_self]
      rw [h₁,h₂,sub_zero]
    have he' := congrArg star he
    simpa only [star_mul,(adaptedBlock_symmetric H n i).star_eq,
      (adaptedBlock_symmetric H n j).star_eq,star_zero] using he'

theorem adaptedBlock_orthogonal_inner (hn : Monotone n) {i j : ℕ} (h : i ≠ j) (x y : H) :
    ⟪adaptedBlock H n i x,adaptedBlock H n j y⟫_ℝ = 0 := by
  rw [← (adaptedBlock_symmetric H n i).star_eq,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  have he := congrArg (fun T : H →L[ℝ] H => T y) (adaptedBlock_orthogonal H n hn h)
  change adaptedBlock H n i (adaptedBlock H n j y) = 0 at he
  rw [he,inner_zero_right]

omit [CompleteSpace H] in
theorem finiteProjection_tendsto (hn : Tendsto n atTop atTop) (x : H) :
    Tendsto (fun j => finiteProjection H (n j) x) atTop (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (j : ℕ) : ‖finiteProjection H (n j) x-x‖ = ‖finiteTail H (n j) x‖ := by
    rw [finiteTail_apply,norm_sub_rev]
  simpa only [he,Function.comp_def] using (tendsto_finiteTail_norm H x).comp hn

omit [CompleteSpace H] in
theorem adaptedBlock_span_dense (hn : Tendsto n atTop atTop) (h0 : n 0 = 0) :
    Dense ((Submodule.span ℝ (⋃ j, Set.range (adaptedBlock H n j))) : Set H) := by
  intro x
  apply mem_closure_of_tendsto (finiteProjection_tendsto H n hn x)
  apply Eventually.of_forall
  intro N
  let P := Submodule.span ℝ (⋃ j, Set.range (adaptedBlock H n j))
  have hc : finiteProjection H (n N) x = ∑ j ∈ Finset.range N, adaptedBlock H n j x := by
    rw [← adaptedBlock_telescope H n N h0,sum_apply]
  rw [hc]
  exact P.sum_mem fun j _ => Submodule.subset_span (mem_iUnion.mpr ⟨j,x,rfl⟩)

end Bost.Amenable.HigsonKasparov
