module

public import Bost.Amenable.HigsonKasparovWeightCommutator

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H] [CompleteSpace H]
  (n : ℕ → ℕ)

def weightCore : Submodule ℝ H := ⨆ j, denseFiniteSpan H (n j)

omit [CompleteSpace H] in
theorem weightCore_mem (hn : Monotone n) (x : H) :
    x ∈ weightCore H n ↔ ∃ j, x ∈ denseFiniteSpan H (n j) :=
  Submodule.mem_iSup_of_directed _ ((denseFiniteSpan_mono H).comp hn).directed_le

omit [CompleteSpace H] in
theorem dense_weightCore (ht : Tendsto n atTop atTop) : Dense (weightCore H n : Set H) := by
  intro x
  apply mem_closure_of_tendsto (finiteProjection_tendsto H n ht x)
  exact Eventually.of_forall fun j => le_iSup (fun k => denseFiniteSpan H (n k)) j
    (((denseFiniteSpan H (n j)).orthogonalProjectionOnto x).property)

theorem weightCore_domain (hn : Monotone n) (h0 : n 0 = 0) (ht : Tendsto n atTop atTop) :
    weightCore H n ≤ (adaptedWeight H n ht).domain := by
  intro x hx
  obtain ⟨j,hj⟩ := (weightCore_mem H n hn x).mp hx
  exact adaptedWeight_of_summable_tail H n hn h0 ht x (summable_tail_of_finite_span H n hn j x hj)

omit [CompleteSpace H] in
theorem finiteProjection_commute (i j : ℕ) : Commute (finiteProjection H i) (finiteProjection H j) := by
  change finiteProjection H i*finiteProjection H j = finiteProjection H j*finiteProjection H i
  rw [finiteProjection_mul,finiteProjection_mul,min_comm]

theorem adaptedResolvent_projection (j : ℕ) (x : H) :
    adaptedResolvent H n (finiteProjection H j x) = finiteProjection H j (adaptedResolvent H n x) := by
  rw [adaptedResolvent_apply,adaptedResolvent_apply]
  have hs : Summable fun k => projectionResolventTerm H n k x := by
    change Summable ((ContinuousLinearMap.apply ℝ H x) ∘ (projectionResolventTerm H n))
    exact (ContinuousLinearMap.apply ℝ H x).summable (summable_projectionResolventTerm H n)
  rw [(finiteProjection H j).map_tsum hs]
  apply tsum_congr
  intro k
  change projectionResolventWeight k • finiteProjection H (n (k+1)) (finiteProjection H j x) =
    finiteProjection H j (projectionResolventWeight k • finiteProjection H (n (k+1)) x)
  rw [map_smul]
  exact congrArg (fun L : H →L[ℝ] H => projectionResolventWeight k • L x) (finiteProjection_commute H _ _).eq

theorem adaptedResolvent_core (hn : Monotone n) (x : weightCore H n) :
    adaptedResolvent H n (x : H) ∈ weightCore H n := by
  obtain ⟨j,hj⟩ := (weightCore_mem H n hn x).mp x.property
  have hp : finiteProjection H (n j) x = x := finiteProjection_self H _ _ hj
  apply (weightCore_mem H n hn _).mpr
  refine ⟨j,?_⟩
  have he := adaptedResolvent_projection H n (n j) (x : H)
  rw [hp] at he
  exact (denseFiniteSpan H (n j)).starProjection_eq_self_iff.mp he.symm

variable {H n} {G : Type*} [Group G] [TopologicalSpace G] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle) (K : CompactExhaustion G)

abbrev adaptedN := adaptedExhaustion A hlinear hcocycle K

abbrev adaptedHt := adaptedExhaustion_cofinal A hlinear hcocycle K

theorem adaptedLinear_core_domain (g : G) (x : weightCore H (adaptedN A hlinear hcocycle K)) :
    A.linear g (x : H) ∈ (adaptedWeight H (adaptedN A hlinear hcocycle K) (adaptedHt A hlinear hcocycle K)).domain := by
  let n := adaptedN A hlinear hcocycle K
  have hn : Monotone n := (adaptedExhaustion_strictMono A hlinear hcocycle K).monotone
  obtain ⟨j,hj⟩ := (weightCore_mem H n hn x).mp x.property
  exact adaptedWeight_of_summable_tail H n hn rfl (adaptedHt A hlinear hcocycle K) _
    (summable_adaptedLinear_finite_span A hlinear hcocycle K g j x hj)

def adaptedCoreInclusion :
    weightCore H (adaptedN A hlinear hcocycle K) →ₗ[ℝ]
      (adaptedWeight H (adaptedN A hlinear hcocycle K) (adaptedHt A hlinear hcocycle K)).domain :=
  Submodule.inclusion (weightCore_domain H _ (adaptedExhaustion_strictMono A hlinear hcocycle K).monotone
    rfl (adaptedHt A hlinear hcocycle K))

def adaptedLinearCore (g : G) :
    weightCore H (adaptedN A hlinear hcocycle K) →ₗ[ℝ]
      (adaptedWeight H (adaptedN A hlinear hcocycle K) (adaptedHt A hlinear hcocycle K)).domain :=
  ((A.linear g).toLinearEquiv.toLinearMap.comp (weightCore H _).subtype).codRestrict _
    (adaptedLinear_core_domain A hlinear hcocycle K g)

def adaptedCoreCommutator (g : G) : weightCore H (adaptedN A hlinear hcocycle K) →ₗ[ℝ] H :=
  let T := adaptedWeight H (adaptedN A hlinear hcocycle K) (adaptedHt A hlinear hcocycle K)
  T.toFun.comp (adaptedLinearCore A hlinear hcocycle K g) -
    (A.linear g).toLinearEquiv.toLinearMap.comp (T.toFun.comp (adaptedCoreInclusion A hlinear hcocycle K))

theorem norm_adaptedCoreCommutator_sum_bound (g : G)
    (x : weightCore H (adaptedN A hlinear hcocycle K)) :
    let n := adaptedN A hlinear hcocycle K
    let U := adaptedLinearOp A g
    ‖adaptedCoreCommutator A hlinear hcocycle K g x‖ ≤
      (2*‖U‖+(∑' j, ‖forwardProjectionError H n U j‖)+(∑' j, ‖forwardProjectionError H n (star U) j‖))*‖x‖ := by
  let n := adaptedN A hlinear hcocycle K
  let U := adaptedLinearOp A g
  let C := ∑' j, ‖forwardProjectionError H n U j‖
  let D := ∑' j, ‖forwardProjectionError H n (star U) j‖
  have hC := summable_adaptedForwardError A hlinear hcocycle K g
  have hD : Summable fun j => ‖forwardProjectionError H n (star U) j‖ := by
    rw [adaptedLinearOp_star A g]
    exact summable_adaptedForwardError A hlinear hcocycle K g⁻¹
  have hn := (adaptedExhaustion_strictMono A hlinear hcocycle K).monotone
  let B := 2*‖U‖+C+D
  obtain ⟨j,hj⟩ := (weightCore_mem H n hn x).mp x.property
  have h₁ := summable_tail_of_finite_span H n hn j (x : H) hj
  have h₂ := summable_adaptedLinear_finite_span A hlinear hcocycle K g j x hj
  have hlim₁ : Tendsto (fun N => partialWeight H n N (x : H)) atTop
      (𝓝 (adaptedWeight H n (adaptedHt A hlinear hcocycle K) (adaptedCoreInclusion A hlinear hcocycle K x))) := by
    have he := adaptedWeight_from_tail_sum H n hn rfl (adaptedHt A hlinear hcocycle K) (x : H) h₁
    have hx : adaptedCoreInclusion A hlinear hcocycle K x = ⟨x,adaptedWeight_of_summable_tail H n hn rfl
        (adaptedHt A hlinear hcocycle K) x h₁⟩ := Subtype.ext rfl
    rw [hx,he]
    simpa only [partialWeight,sum_apply] using h₁.hasSum.tendsto_sum_nat
  have hlim₂ : Tendsto (fun N => partialWeight H n N (U x)) atTop
      (𝓝 (adaptedWeight H n (adaptedHt A hlinear hcocycle K) (adaptedLinearCore A hlinear hcocycle K g x))) := by
    have he := adaptedWeight_from_tail_sum H n hn rfl (adaptedHt A hlinear hcocycle K) (U x) h₂
    have hx : adaptedLinearCore A hlinear hcocycle K g x = ⟨U x,adaptedWeight_of_summable_tail H n hn rfl
        (adaptedHt A hlinear hcocycle K) (U x) h₂⟩ := Subtype.ext rfl
    rw [hx,he]
    change Summable (fun k => finiteTail H (n k) (U x)) at h₂
    simpa only [partialWeight,sum_apply] using h₂.hasSum.tendsto_sum_nat
  have hl : Tendsto (fun N => partialWeight H n (N+1) (U x)-U (partialWeight H n (N+1) x)) atTop
      (𝓝 (adaptedCoreCommutator A hlinear hcocycle K g x)) :=
    (hlim₂.sub (U.continuous.tendsto _ |>.comp hlim₁)).comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto hl.norm
  apply Eventually.of_forall
  intro N
  change ‖(partialWeight H n (N+1)*U-U*partialWeight H n (N+1)) x‖ ≤ B*‖x‖
  refine ((partialWeight H n (N+1)*U-U*partialWeight H n (N+1)).le_opNorm x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact partialWeight_commutator_bound H n hn rfl U C D
    (fun M => hC.sum_le_tsum _ fun k _ => norm_nonneg _)
    (fun M => hD.sum_le_tsum _ fun k _ => norm_nonneg _) N

theorem norm_adaptedCoreCommutator_bound (g : G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : weightCore H (adaptedN A hlinear hcocycle K),
      ‖adaptedCoreCommutator A hlinear hcocycle K g x‖ ≤ C*‖x‖ := by
  let n := adaptedN A hlinear hcocycle K
  let U := adaptedLinearOp A g
  refine ⟨2*‖U‖+(∑' j, ‖forwardProjectionError H n U j‖)+(∑' j, ‖forwardProjectionError H n (star U) j‖),
    by positivity,?_⟩
  exact norm_adaptedCoreCommutator_sum_bound A hlinear hcocycle K g

end Bost.Amenable.HigsonKasparov
