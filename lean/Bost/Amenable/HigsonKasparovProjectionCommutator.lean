module

public import Bost.Amenable.HigsonKasparovProjectionBlocks

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H] [CompleteSpace H]
  (n : ℕ → ℕ)

theorem norm_adaptedBlock_le (hn : Monotone n) (j : ℕ) : ‖adaptedBlock H n j‖ ≤ 1 := by
  let P := adaptedBlock H n j
  have hp : IsIdempotentElem P := adaptedBlock_self H n hn j
  have hs : IsSelfAdjoint P := adaptedBlock_symmetric H n j
  have he : ‖star P*P‖ = ‖P‖*‖P‖ := CStarRing.norm_star_mul_self
  rw [hs.star_eq,hp.eq] at he
  change ‖P‖ ≤ 1
  nlinarith [norm_nonneg P]

omit [SeparableSpace H] [CompleteSpace H] in
theorem norm_sq_sum_orthogonal {I : Type*} (s : Finset I) (x : I → H)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i,x j⟫_ℝ = 0) :
    ‖∑ i ∈ s, x i‖^2 = ∑ i ∈ s, ‖x i‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,norm_add_sq_real]
    have hcross : ⟪x a,∑ i ∈ s, x i⟫_ℝ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j hj => h a (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) (fun e => ha (e ▸ hj))
    rw [hcross, mul_zero,add_zero]
    exact congrArg (fun r => ‖x a‖^2+r) (ih (fun i hi j hj hne =>
      h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne))

theorem norm_neighborBlockSum_le (hn : Monotone n) (h0 : n 0 = 0) (U : H →L[ℝ] H) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, adaptedBlock H n (j+1) * U * adaptedBlock H n j‖ ≤ ‖U‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [sum_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have h₁ : ‖∑ j ∈ Finset.range N, (adaptedBlock H n (j+1)*U*adaptedBlock H n j) x‖^2 =
      ∑ j ∈ Finset.range N, ‖(adaptedBlock H n (j+1)*U*adaptedBlock H n j) x‖^2 := by
    apply norm_sq_sum_orthogonal H
    intro i _ j _ hij
    change ⟪adaptedBlock H n (i+1) (U (adaptedBlock H n i x)),
      adaptedBlock H n (j+1) (U (adaptedBlock H n j x))⟫_ℝ = 0
    exact adaptedBlock_orthogonal_inner H n hn (fun h => hij (Nat.add_right_cancel h)) _ _
  have h₂ : ∑ j ∈ Finset.range N, ‖(adaptedBlock H n (j+1)*U*adaptedBlock H n j) x‖^2 ≤
      ∑ j ∈ Finset.range N, (‖U‖*‖adaptedBlock H n j x‖)^2 := by
    apply Finset.sum_le_sum
    intro j _
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    change ‖adaptedBlock H n (j+1) (U (adaptedBlock H n j x))‖ ≤ _
    exact ((adaptedBlock H n (j+1)).le_opNorm _).trans
      (((mul_le_mul_of_nonneg_right (norm_adaptedBlock_le H n hn (j+1)) (norm_nonneg _)).trans_eq (one_mul _)).trans
        (U.le_opNorm _))
  have h₃ : ∑ j ∈ Finset.range N, ‖adaptedBlock H n j x‖^2 ≤ ‖x‖^2 := by
    rw [← norm_sq_sum_orthogonal H (Finset.range N) (fun j => adaptedBlock H n j x)
      (fun i _ j _ hij => adaptedBlock_orthogonal_inner H n hn hij _ _),
      ← sum_apply,adaptedBlock_telescope H n N h0]
    exact pow_le_pow_left₀ (norm_nonneg _) ((denseFiniteSpan H (n N)).norm_starProjection_apply_le x) 2
  rw [h₁]
  refine h₂.trans ?_
  simp only [mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)

def forwardProjectionCross (U : H →L[ℝ] H) (j : ℕ) : H →L[ℝ] H :=
  finiteTail H (n (j+1)) * U * finiteProjection H (n (j+1))

def forwardProjectionError (U : H →L[ℝ] H) (j : ℕ) : H →L[ℝ] H :=
  finiteTail H (n (j+2)) * U * finiteProjection H (n (j+1)) +
    adaptedBlock H n (j+1) * U * finiteProjection H (n j)

omit [CompleteSpace H] in
theorem forwardProjectionCross_split (U : H →L[ℝ] H) (j : ℕ) :
    forwardProjectionCross H n U j = adaptedBlock H n (j+1) * U * adaptedBlock H n j +
      forwardProjectionError H n U j := by
  unfold forwardProjectionCross forwardProjectionError finiteTail adaptedBlock
  noncomm_ring

theorem forwardProjectionError_norm (hn : Monotone n) (U : H →L[ℝ] H) (j : ℕ) :
    ‖forwardProjectionError H n U j‖ ≤
      ‖finiteTail H (n (j+2)) * U * finiteProjection H (n (j+1))‖ +
      ‖finiteTail H (n (j+1)) * U * finiteProjection H (n j)‖ := by
  have hblock : adaptedBlock H n (j+1)*finiteTail H (n (j+1)) = adaptedBlock H n (j+1) := by
    rw [finiteTail,mul_sub,mul_one]
    have h : adaptedBlock H n (j+1)*finiteProjection H (n (j+1)) = 0 := by
      rw [adaptedBlock,sub_mul,finiteProjection_large_small H _ _ (hn (j+1).le_succ),
        finiteProjection_large_small H _ _ le_rfl,sub_self]
    rw [h,sub_zero]
  have hterm : adaptedBlock H n (j+1)*U*finiteProjection H (n j) =
      adaptedBlock H n (j+1)*(finiteTail H (n (j+1))*U*finiteProjection H (n j)) := by
    rw [← mul_assoc,← mul_assoc,hblock]
  rw [forwardProjectionError]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [hterm]
  exact (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_right (norm_adaptedBlock_le H n hn _) (norm_nonneg _)).trans_eq (one_mul _))

theorem forwardProjectionCross_sum_bound (hn : Monotone n) (h0 : n 0 = 0)
    (U : H →L[ℝ] H) (C : ℝ)
    (hC : ∀ N, ∑ j ∈ Finset.range N, ‖forwardProjectionError H n U j‖ ≤ C) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, forwardProjectionCross H n U j‖ ≤ ‖U‖+C := by
  simp_rw [forwardProjectionCross_split]
  rw [Finset.sum_add_distrib]
  exact (norm_add_le _ _).trans (add_le_add (norm_neighborBlockSum_le H n hn h0 U N)
    ((norm_sum_le _ _).trans (hC N)))

end Bost.Amenable.HigsonKasparov
