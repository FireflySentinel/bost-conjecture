module

public import Bost.LocallyCompact.InducedHilbertModule
public import Bost.Analytic.CompactInduction
public import Bost.Analytic.KasparovCycle

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap ZeroAtInftyContinuousMap
open scoped ZeroAtInfty Classical

namespace Bost.Analytic.HilbertModule


variable {𝕜 B X : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace 𝕜 B] [CompleteSpace B] [TopologicalSpace X] [DiscreteTopology X]
    (M : HilbertModule 𝕜 B)

def inducedFieldOperator (T : X → (M.V →L[𝕜] M.V)) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖T x‖ ≤ C) :
    C₀(X, M.V) →L[𝕜] C₀(X, M.V) := by
  let F : C₀(X, M.V) →ₗ[𝕜] C₀(X, M.V) :=
    { toFun := fun v => sectionOfNormBound (fun x => T x (v x)) v C fun x =>
        ((T x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))
      map_add' v w := ZeroAtInftyContinuousMap.ext fun x => map_add (T x) (v x) (w x)
      map_smul' r v := ZeroAtInftyContinuousMap.ext fun x => map_smul (T x) r (v x) }
  refine F.mkContinuous C fun v => (BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg v))).mpr ?_
  intro x
  exact ((T x).le_opNorm (v x)).trans (mul_le_mul (h x) (v.toBCF.norm_coe_le_norm x) (norm_nonneg _) hC)

omit [CompleteSpace B] in
@[simp] theorem inducedFieldOperator_apply (T : X → (M.V →L[𝕜] M.V)) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖T x‖ ≤ C)
    (v : C₀(X, M.V)) (x : X) : M.inducedFieldOperator T hC h v x = T x (v x) := rfl

omit [CompleteSpace B] in
theorem inducedFieldOperator_norm_le (T : X → (M.V →L[𝕜] M.V)) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖T x‖ ≤ C) :
    ‖M.inducedFieldOperator T hC h‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg v))).mpr
  intro x
  exact ((T x).le_opNorm (v x)).trans (mul_le_mul (h x) (v.toBCF.norm_coe_le_norm x) (norm_nonneg _) hC)

def singletonSection {V : Type*} [NormedAddCommGroup V] (x : X) (v : V) : C₀(X, V) where
  toFun y := if y = x then v else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    apply tendsto_const_nhds.congr'
    filter_upwards [(Set.finite_singleton x).compl_mem_cofinite] with y hy
    change y ≠ x at hy
    simp only [hy, ite_false]

def inducedSingletonOperator (x : X) : (M.V →L[𝕜] M.V) →L[𝕜] (C₀(X, M.V) →L[𝕜] C₀(X, M.V)) := by
  let F (T : M.V →L[𝕜] M.V) := M.inducedFieldOperator (fun y => if y = x then T else 0) (norm_nonneg T)
    (fun y => by split; exact le_rfl; simpa only [norm_zero] using norm_nonneg T)
  have hF (T : M.V →L[𝕜] M.V) (v : C₀(X, M.V)) (y : X) : F T v y = if y = x then T (v y) else 0 := by
    by_cases hy : y = x <;> simp [F, hy]
  let L : (M.V →L[𝕜] M.V) →ₗ[𝕜] (C₀(X, M.V) →L[𝕜] C₀(X, M.V)) :=
    { toFun := F
      map_add' T S := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => by
        change F (T+S) v y = F T v y + F S v y
        rw [hF, hF, hF]
        by_cases hy : y = x <;> simp [hy]
      map_smul' r T := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => by
        change F (r • T) v y = r • F T v y
        rw [hF, hF]
        by_cases hy : y = x <;> simp [hy] }
  refine LinearMap.mkContinuous (E := M.V →L[𝕜] M.V) (F := C₀(X, M.V) →L[𝕜] C₀(X, M.V)) L 1 fun T => ?_
  rw [one_mul]
  change ‖F T‖ ≤ ‖T‖
  exact M.inducedFieldOperator_norm_le (fun y => if y = x then T else 0) (norm_nonneg T)
    (fun y => by split; exact le_rfl; simpa only [norm_zero] using norm_nonneg T)

omit [CompleteSpace B] in
theorem inducedSingletonOperator_apply (x : X) (T : M.V →L[𝕜] M.V) (v : C₀(X, M.V)) (y : X) :
    M.inducedSingletonOperator x T v y = if y = x then T (v y) else 0 := by
  change (if y = x then T else 0) (v y) = _
  by_cases hy : y = x <;> simp [hy]

omit [CompleteSpace B] in
theorem inducedSingletonOperator_mem_compact (x : X) {T : M.V →L[𝕜] M.V} (hT : T ∈ M.compactOperators) :
    M.inducedSingletonOperator x T ∈ (M.inducedSectionHilbertModule (X := X)).compactOperators := by
  let N := M.inducedSectionHilbertModule (X := X)
  refine M.mapsTo_compact N (M.inducedSingletonOperator x) (fun v w => ?_) hT
  have h : M.inducedSingletonOperator x (M.rankOne v w) = N.rankOne (singletonSection x v) (singletonSection x w) := by
    apply ContinuousLinearMap.ext
    intro z
    apply ZeroAtInftyContinuousMap.ext
    intro y
    rw [M.inducedSingletonOperator_apply, N.rankOne_apply]
    change (if y = x then M.rankOne v w (z y) else 0) =
      M.right (M.inner (singletonSection x w y) (z y)) (singletonSection x v y)
    by_cases hy : y = x <;> simp [singletonSection, hy]
  rw [h]
  exact N.rankOne_mem_compact _ _

def inducedCompactFieldOperator (S : C₀(X, ↥M.compactOperators)) : C₀(X, M.V) →L[𝕜] C₀(X, M.V) :=
  M.inducedFieldOperator (fun x => (S x).val) (norm_nonneg S) (fun x => S.toBCF.norm_coe_le_norm x)

omit [CompleteSpace B] in
@[simp] theorem inducedCompactFieldOperator_apply (S : C₀(X, ↥M.compactOperators)) (v : C₀(X, M.V)) (x : X) :
    M.inducedCompactFieldOperator S v x = (S x).val (v x) := rfl

omit [CompleteSpace B] in
private theorem inducedCompactFieldOperator_cut (S : C₀(X, ↥M.compactOperators)) (D : Finset X) :
    M.inducedCompactFieldOperator (cutInducedRows D S) = ∑ x ∈ D, M.inducedSingletonOperator x (S x).val := by
  apply ContinuousLinearMap.ext
  intro v
  apply ZeroAtInftyContinuousMap.ext
  intro y
  let e : (C₀(X, M.V) →L[𝕜] C₀(X, M.V)) →+ M.V :=
    { toFun := fun T => T v y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change M.inducedCompactFieldOperator (cutInducedRows D S) v y = e (∑ x ∈ D, M.inducedSingletonOperator x (S x).val)
  rw [map_sum]
  have he (x : X) : e (M.inducedSingletonOperator x (S x).val) = if y = x then (S x).val (v y) else 0 :=
    M.inducedSingletonOperator_apply x (S x).val v y
  simp only [he, Finset.sum_ite_eq, inducedCompactFieldOperator_apply, cutInducedRows_apply]
  by_cases h : y ∈ D <;> simp [h]

omit [CompleteSpace B] in
private theorem inducedCompactFieldOperator_sub_norm_le (S F : C₀(X, ↥M.compactOperators)) :
    ‖M.inducedCompactFieldOperator S - M.inducedCompactFieldOperator F‖ ≤ ‖S - F‖ := by
  apply ContinuousLinearMap.opNorm_le_bound
    (M.inducedCompactFieldOperator S - M.inducedCompactFieldOperator F) (norm_nonneg (S - F))
  intro v
  change ‖(M.inducedCompactFieldOperator S v - M.inducedCompactFieldOperator F v).toBCF‖ ≤ ‖S - F‖ * ‖v‖
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg (S - F)) (norm_nonneg v))).mpr
  intro x
  change ‖(S x).val (v x) - (F x).val (v x)‖ ≤ ‖S - F‖ * ‖v‖
  have h := ((S - F) x).val.le_opNorm (v x)
  change ‖(S x).val (v x) - (F x).val (v x)‖ ≤ ‖(S - F) x‖ * ‖v x‖ at h
  exact h.trans (mul_le_mul ((S - F).toBCF.norm_coe_le_norm x) (v.toBCF.norm_coe_le_norm x)
    (norm_nonneg (v x)) (norm_nonneg (S - F)))

private theorem continuous_of_normDifference_le {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (T : V → W) (h : ∀ v w, ‖T v - T w‖ ≤ ‖v - w‖) : Continuous T :=
  (LipschitzWith.of_dist_le_mul (K := 1) (f := T) fun v w => by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using h v w).continuous

omit [CompleteSpace B] in
theorem continuous_inducedCompactFieldOperator :
    Continuous (fun S : C₀(X, ↥M.compactOperators) => M.inducedCompactFieldOperator S) :=
  continuous_of_normDifference_le M.inducedCompactFieldOperator M.inducedCompactFieldOperator_sub_norm_le

private theorem tendsto_of_norm_sub_le_one_div {V : Type*} [NormedAddCommGroup V] (t : ℕ → V) (v : V)
    (h : ∀ n, ‖t n - v‖ ≤ 1 / ((n : ℝ) + 1)) : Tendsto t atTop (𝓝 v) :=
  tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun n => norm_nonneg (t n - v)) h tendsto_one_div_add_atTop_nhds_zero_nat)

omit [CompleteSpace B] in
theorem inducedCompactFieldOperator_mem_compact (S : C₀(X, ↥M.compactOperators)) :
    M.inducedCompactFieldOperator S ∈ (M.inducedSectionHilbertModule (X := X)).compactOperators := by
  let N := M.inducedSectionHilbertModule (X := X)
  let K : Set (C₀(X, M.V) →L[𝕜] C₀(X, M.V)) := N.compactOperators
  have hclosed : IsClosed K := N.isClosed_compactOperators
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose D hD using fun n => exists_cutInducedRows_close S (hε n)
  let F (n : ℕ) := cutInducedRows (D n) S
  let T (n : ℕ) := M.inducedCompactFieldOperator (F n)
  have hmem (n : ℕ) : T n ∈ K := by
    change M.inducedCompactFieldOperator (cutInducedRows (D n) S) ∈ N.compactOperators
    rw [inducedCompactFieldOperator_cut]
    exact N.compactOperators.sum_mem fun x hx => M.inducedSingletonOperator_mem_compact x (S x).property
  have hlim : Tendsto T atTop (𝓝 (M.inducedCompactFieldOperator S)) :=
    tendsto_of_norm_sub_le_one_div T (M.inducedCompactFieldOperator S) fun n => by
    rw [norm_sub_rev (T n)]
    exact (M.inducedCompactFieldOperator_sub_norm_le S (F n)).trans (hD n)
  exact hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem)

section Generation

variable [StarModule 𝕜 B] [Countable X] [Nonempty X]

private def singletonSectionCLM (x : X) : M.V →L[𝕜] C₀(X, M.V) := by
  let F : M.V →ₗ[𝕜] C₀(X, M.V) :=
    { toFun := singletonSection x
      map_add' v w := ZeroAtInftyContinuousMap.ext fun y => by by_cases h : y = x <;> simp [singletonSection, h]
      map_smul' r v := ZeroAtInftyContinuousMap.ext fun y => by by_cases h : y = x <;> simp [singletonSection, h] }
  refine LinearMap.mkContinuous (E := M.V) (F := C₀(X, M.V)) F 1 fun v => ?_
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr
  intro y
  change ‖(if y = x then v else 0)‖ ≤ ‖v‖
  split <;> simp

omit [CompleteSpace B] in
omit [StarModule 𝕜 B] in
theorem inducedSectionHilbertModule_countablyGenerated (hM : M.CountablyGenerated) :
    (M.inducedSectionHilbertModule (X := X)).CountablyGenerated := by
  obtain ⟨v, hv⟩ := hM
  obtain ⟨index, hi⟩ := exists_surjective_nat (X × ℕ)
  let N := M.inducedSectionHilbertModule (X := X)
  let w (n : ℕ) : C₀(X, M.V) := singletonSection (index n).1 (v (index n).2)
  refine ⟨w, ?_⟩
  let U := Submodule.span 𝕜 {z : C₀(X, M.V) | ∃ n b, N.right b (w n) = z}
  let W := U.topologicalClosure
  have hW : IsClosed (W : Set (C₀(X, M.V))) := Submodule.isClosed_topologicalClosure U
  have hgen (x : X) (n : ℕ) (b : B) : singletonSection x (M.right b (v n)) ∈ U := by
    obtain ⟨k, hk⟩ := hi (x, n)
    apply Submodule.subset_span
    refine ⟨k, singletonSection x b, ?_⟩
    apply ZeroAtInftyContinuousMap.ext
    intro y
    change (M.inducedSectionHilbertModule.right (singletonSection x b) (w k)) y =
      singletonSection x (M.right b (v n)) y
    rw [M.inducedSectionHilbertModule_right]
    simp only [w, hk]
    by_cases hy : y = x <;> simp [singletonSection, hy]
  have hsingle (x : X) (z : M.V) : singletonSection x z ∈ W := by
    let T := M.singletonSectionCLM x
    have hmem : (Submodule.span 𝕜 {z : M.V | ∃ n b, M.right b (v n) = z}) ≤ W.comap T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, b, rfl⟩
      exact U.le_topologicalClosure (hgen x n b)
    exact closure_minimal hmem (hW.preimage T.continuous) (hv z)
  have hcut (f : C₀(X, M.V)) (D : Finset X) : cutInducedRows D f ∈ W := by
    have h : cutInducedRows D f = ∑ x ∈ D, singletonSection x (f x) := by
      apply ZeroAtInftyContinuousMap.ext
      intro y
      let e : C₀(X, M.V) →+ M.V := { toFun := fun g => g y, map_zero' := rfl, map_add' := fun _ _ => rfl }
      change cutInducedRows D f y = e (∑ x ∈ D, singletonSection x (f x))
      rw [map_sum]
      simp only [show ∀ x, e (singletonSection x (f x)) = if y = x then f x else 0 from fun _ => rfl,
        Finset.sum_ite_eq, cutInducedRows_apply]
    rw [h]
    exact W.sum_mem fun x hx => hsingle x (f x)
  intro f
  change f ∈ W
  choose D hD using fun n : ℕ => exists_cutInducedRows_close f (show 0 < (1 : ℝ) / ((n : ℝ) + 1) by positivity)
  let t (n : ℕ) := cutInducedRows (D n) f
  have hlim : Tendsto t atTop (𝓝 f) := tendsto_of_norm_sub_le_one_div t f fun n => by
    rw [norm_sub_rev (t n)]
    exact hD n
  exact hW.mem_of_tendsto hlim (Eventually.of_forall fun n => hcut f (D n))

end Generation

end Bost.Analytic.HilbertModule
