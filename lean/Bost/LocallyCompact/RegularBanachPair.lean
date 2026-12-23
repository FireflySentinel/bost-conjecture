module

public import Bost.LocallyCompact.BanachPairFredholm
public import Mathlib.Topology.ApproximateUnit

@[expose] public section

noncomputable section
open Filter Set ContinuousLinearMap

namespace Bost.Analytic.BanachPair

section UniformApproximation

variable {A : Type*} [NonUnitalNormedRing A] {l : Filter A}

theorem eventually_uniformApproximateUnit_left (hl : l.IsApproximateUnit)
    (hNorm : ∀ᶠ e in l, ‖e‖ ≤ 1) {S : Set A} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ e in l, ∀ a ∈ S, ‖e * a - a‖ < ε := by
  classical
  let δ := ε / 3
  have hδ : 0 < δ := by positivity
  obtain ⟨D, _, hDf, hSD⟩ := hS.finite_cover_balls hδ
  have hD₀ : ∀ᶠ e in l, ∀ b ∈ hDf.toFinset, e * b ∈ Metric.ball b δ :=
    (Filter.eventually_all_finset hDf.toFinset).mpr fun b _ =>
      (hl.tendsto_mul_right b).eventually (Metric.ball_mem_nhds b hδ)
  have hD : ∀ᶠ e in l, ∀ b ∈ D, ‖e * b - b‖ < δ := by
    simpa only [Set.Finite.mem_toFinset, Metric.mem_ball, dist_eq_norm] using hD₀
  filter_upwards [hNorm, hD] with e heN heD
  intro a ha
  obtain ⟨b, hb, hab⟩ := Set.mem_iUnion₂.mp (hSD ha)
  have hdist : ‖a - b‖ < δ := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hab
  have he : ‖e * (a - b)‖ ≤ ‖a - b‖ :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right heN (norm_nonneg _)).trans_eq (one_mul _))
  have hnorm : ‖e * a - a‖ ≤ ‖e * (a - b)‖ + ‖e * b - b‖ + ‖a - b‖ := by
    rw [show e * a - a = (e * (a - b) + (e * b - b)) - (a - b) by noncomm_ring]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  dsimp [δ] at hdist
  have hb' := heD b hb
  dsimp [δ] at hb'
  linarith

end UniformApproximation

theorem rightApproximation_of_left {A : Type*} [NonUnitalNormedRing A] [StarRing A] [NormedStarGroup A]
    (h : ∀ (a : A) {ε : ℝ}, 0 < ε → ∃ e : A, ‖e‖ ≤ 1 ∧ ‖e * a - a‖ < ε)
    (a : A) {ε : ℝ} (hε : 0 < ε) : ∃ e : A, ‖e‖ ≤ 1 ∧ ‖a * e - a‖ < ε := by
  obtain ⟨e, he, hea⟩ := h (star a) hε
  refine ⟨star e, (norm_star e).le.trans he, ?_⟩
  calc
    ‖a * star e - a‖ = ‖star (e * star a - star a)‖ := by simp only [star_sub, star_mul, star_star]
    _ = ‖e * star a - star a‖ := norm_star _
    _ < ε := hea

variable (𝕜 : Type) (B : Type*) [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]

abbrev regularPair : BanachPair 𝕜 B where
  Left := B
  Right := B
  left := ContinuousLinearMap.mul 𝕜 B
  right := (ContinuousLinearMap.mul 𝕜 B).flip
  pairing := ContinuousLinearMap.mul 𝕜 B
  left_mul := mul_assoc
  right_mul a b x := (mul_assoc x a b).symm
  pairing_left := mul_assoc
  pairing_right a x y := (mul_assoc x y a).symm
  pairing_bound := norm_mul_le

local notation "E" => regularPair 𝕜 B

def regularOperator : B →L[𝕜] (E).Operator :=
  (ContinuousLinearMap.mul 𝕜 B).flip.prod (ContinuousLinearMap.mul 𝕜 B)

theorem norm_regularOperator_le (b : B) : ‖regularOperator 𝕜 B b‖ ≤ ‖b‖ := by
  change max ‖(ContinuousLinearMap.mul 𝕜 B).flip b‖ ‖ContinuousLinearMap.mul 𝕜 B b‖ ≤ ‖b‖
  refine max_le (opNorm_le_bound _ (norm_nonneg _) fun z => ?_) (opNorm_le_bound _ (norm_nonneg _) fun z => ?_)
  · change ‖z * b‖ ≤ ‖b‖ * ‖z‖
    rw [mul_comm]
    exact norm_mul_le _ _
  · exact norm_mul_le _ _

theorem regularOperator_mul (a b : B) :
    regularOperator 𝕜 B (a * b) = composeOperator (regularOperator 𝕜 B a) (regularOperator 𝕜 B b) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
  · exact (mul_assoc x a b).symm
  · exact mul_assoc a b x

theorem regularOperator_rankOne (x y : B) : (E).rankOne x y = regularOperator 𝕜 B (x * y) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z
  · exact mul_assoc z x y
  · exact (mul_assoc x y z).symm

variable (hApprox : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε)

include hApprox in
theorem norm_regularOperator (b : B) : ‖regularOperator 𝕜 B b‖ = ‖b‖ := by
  apply le_antisymm (norm_regularOperator_le 𝕜 B b)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨e, he, hbe⟩ := hApprox b hε
  calc
    ‖b‖ ≤ ‖b * e‖ + ‖b * e - b‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (b * e) (b * e - b)
    _ ≤ ‖regularOperator 𝕜 B b‖ * ‖e‖ + ε :=
      add_le_add ((le_opNorm ((regularOperator 𝕜 B b).2) e).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) hbe.le
    _ ≤ ‖regularOperator 𝕜 B b‖ * 1 + ε :=
      add_le_add (mul_le_mul_of_nonneg_left he (norm_nonneg _)) le_rfl
    _ = _ := by rw [mul_one]

def regularOperatorIsometry : B →ₗᵢ[𝕜] (E).Operator where
  toLinearMap := (regularOperator 𝕜 B).toLinearMap
  norm_map' := norm_regularOperator 𝕜 B hApprox

include hApprox in
theorem regularOperator_mem_compact (b : B) : regularOperator 𝕜 B b ∈ (E).compactOperators := by
  have h : regularOperator 𝕜 B b ∈ closure ((E).compactOperators : Set (E).Operator) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨e, _, hbe⟩ := hApprox b hε
    refine ⟨regularOperator 𝕜 B (b * e), ?_, ?_⟩
    · rw [← regularOperator_rankOne]
      exact (E).rankOne_mem_compact b e
    · rw [dist_eq_norm, ← map_sub, norm_regularOperator 𝕜 B hApprox, norm_sub_rev]
      exact hbe
  rwa [(E).isClosed_compactOperators.closure_eq] at h

include hApprox in
theorem regularOperator_range_eq_compact :
    Set.range (regularOperator 𝕜 B) = ((E).compactOperators : Set (E).Operator) := by
  let V := (regularOperator 𝕜 B).toLinearMap.range
  have hV : IsClosed (V : Set (E).Operator) :=
    (regularOperatorIsometry 𝕜 B hApprox).isometry.isClosedEmbedding.isClosed_range
  apply Subset.antisymm
  · rintro _ ⟨b, rfl⟩
    exact regularOperator_mem_compact 𝕜 B hApprox b
  · change (Submodule.span 𝕜 _).topologicalClosure ≤ V
    refine Submodule.topologicalClosure_minimal _ ?_ hV
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨x * y, (regularOperator_rankOne 𝕜 B x y).symm⟩

def regularModuleOperator (b : B) : (E).moduleOperatorAlgebra :=
  (E).moduleOperator (regularOperator 𝕜 B b) ⟨fun a x => mul_assoc a x b,
    fun a x => (mul_assoc b x a).symm, fun x y => mul_assoc x b y⟩

def regularCompactComparison : B →ₙₐ[𝕜] (E).compactOperatorAlgebra where
  toFun b := ⟨regularModuleOperator 𝕜 B b,
    TwoSidedIdeal.mem_asIdeal.mpr (((E).mem_compactOperatorIdeal _).mpr (regularOperator_mem_compact 𝕜 B hApprox b))⟩
  map_zero' := by
    apply Subtype.ext
    apply Subtype.ext
    apply (E).operatorComponents_injective
    exact map_zero (regularOperator 𝕜 B)
  map_add' a b := by
    apply Subtype.ext
    apply Subtype.ext
    apply (E).operatorComponents_injective
    exact map_add (regularOperator 𝕜 B) a b
  map_mul' a b := by
    apply Subtype.ext
    apply Subtype.ext
    apply (E).operatorComponents_injective
    exact regularOperator_mul 𝕜 B a b
  map_smul' r b := by
    apply Subtype.ext
    apply Subtype.ext
    apply (E).operatorComponents_injective
    exact map_smul (regularOperator 𝕜 B) r b

theorem regularCompactComparison_isometry : Isometry (regularCompactComparison 𝕜 B hApprox) :=
  isometry_iff_dist_eq.mpr fun x y =>
    (regularOperatorIsometry 𝕜 B hApprox).isometry.dist_eq x y

theorem regularCompactComparison_surjective : Function.Surjective (regularCompactComparison 𝕜 B hApprox) := by
  intro T
  have hT : (E).operatorComponents T.val ∈ (E).compactOperators :=
    ((E).mem_compactOperatorIdeal T.val).mp (TwoSidedIdeal.mem_asIdeal.mp T.property)
  have hr : (E).operatorComponents T.val ∈ Set.range (regularOperator 𝕜 B) :=
    (regularOperator_range_eq_compact 𝕜 B hApprox).symm ▸ hT
  obtain ⟨b, hb⟩ := hr
  refine ⟨b, Subtype.ext (Subtype.ext ((E).operatorComponents_injective ?_))⟩
  exact hb

end Bost.Analytic.BanachPair
