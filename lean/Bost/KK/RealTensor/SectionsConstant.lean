module

public import Bost.KK.RealTensor.SectionsReplacement

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.KK.RealTensor

universe u

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] {E A : Type u}
  [NonUnitalNormedRing E] [StarRing E] [CStarRing E] [NormedSpace ℝ E] [StarModule ℝ E]
  [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

theorem norm_constantReplacement_tens (x : T) (z y : Carrier C(T, E) A) {M e : ℝ}
    (hM : ‖map (evaluationHom (E := E) x) (NonUnitalStarAlgHom.id ℝ A) z‖ ≤ M)
    (he : ‖z - y‖ ≤ e) : ‖constantReplacement (E := E) (A := A) x y‖ ≤ M + e := by
  refine (norm_constantReplacement_le x y).trans ?_
  let F : Carrier C(T, E) A →⋆ₙₐ[ℝ] Carrier E A :=
    map (evaluationHom (E := E) x) (NonUnitalStarAlgHom.id ℝ A)
  change ‖F y‖ ≤ M + e
  change ‖F z‖ ≤ M at hM
  have h₁ : ‖F (z - y)‖ ≤ ‖z - y‖ :=
    RealCStar.norm_map_le (𝕜 := ℝ) (isCStar E A) F _
  rw [map_sub, norm_sub_rev] at h₁
  have h₃ := norm_le_insert' (F y) (F z)
  linarith

theorem norm_central_sub_constant (S : Finset (C(T, E) × A)) (x : T) (h : C(T, ℝ))
    (h01 : ∀ t, h t ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : ∀ t, h t ≠ 0 → ∀ p ∈ S, ‖p.1 t - p.1 x‖ ≤ δ) :
    ‖centralMultiplier h (∑ p ∈ S, tmul p.1 p.2 -
        constantReplacement (A := A) x (∑ p ∈ S, tmul p.1 p.2))‖ ≤ δ * ∑ p ∈ S, ‖p.2‖ := by
  have h₁ : ∑ p ∈ S, tmul p.1 p.2 - constantReplacement (A := A) x (∑ p ∈ S, tmul p.1 p.2) =
      ∑ p ∈ S, tmul (p.1 - ContinuousMap.const T (p.1 x)) p.2 := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [constantReplacement_tmul]
    change _ = tens C(T, E) A ((p.1 - ContinuousMap.const T (p.1 x)) ⊗ₜ p.2)
    rw [TensorProduct.sub_tmul, map_sub]
    rfl
  rw [h₁, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [centralMultiplier_tmul]
  refine (norm_tmul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (ContinuousMap.norm_le _ hδ).2 fun t => ?_
  change ‖h t • (p.1 t - p.1 x)‖ ≤ δ
  by_cases ht : h t = 0
  · rw [ht, zero_smul, norm_zero]
    exact hδ
  · rw [norm_smul, Real.norm_of_nonneg (h01 t).1]
    exact (mul_le_mul (h01 t).2 (hb t ht p hp) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end Bost.KK.RealTensor
