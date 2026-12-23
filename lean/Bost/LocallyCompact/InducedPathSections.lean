module

public import Bost.Analytic.CompactInduction
public import Bost.LocallyCompact.InducedKasparovOperators

@[expose] public section

noncomputable section
open Filter Set Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace Bost.Analytic

variable {P X V : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace X] [DiscreteTopology X] [NormedAddCommGroup V]

theorem exists_uniformSectionTail {F : P → C₀(X, V)} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Finset X, ∀ p x, x ∉ D → ‖F p x‖ < ε := by
  classical
  choose D hD using fun p => exists_cutInducedRows_close (F p) (half_pos hε)
  let U (p : P) := {q : P | dist (F q) (F p) < ε / 2}
  have hU (p : P) : IsOpen (U p) := Metric.isOpen_ball.preimage hF
  have hcover : (univ : Set P) ⊆ ⋃ p : P, U p :=
    fun p _ => mem_iUnion.mpr ⟨p, by simp [U, half_pos hε]⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  refine ⟨S.biUnion D, ?_⟩
  intro p x hx
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hS (mem_univ p))
  have hxq : x ∉ D q := fun h => hx (Finset.mem_biUnion.mpr ⟨q, hq, h⟩)
  have hg : ‖F q x‖ ≤ ε / 2 := by
    have h := (F q - cutInducedRows (D q) (F q)).toBCF.norm_coe_le_norm x
    change ‖F q x - cutInducedRows (D q) (F q) x‖ ≤ ‖F q - cutInducedRows (D q) (F q)‖ at h
    rw [cutInducedRows_apply, ite_eq_right hxq, sub_zero] at h
    exact h.trans (hD q)
  have hf : ‖F p x - F q x‖ < ε / 2 := by
    change dist (F p) (F q) < ε / 2 at hpq
    rw [dist_eq_norm] at hpq
    exact ((F p - F q).toBCF.norm_coe_le_norm x).trans_lt hpq
  calc
    _ ≤ ‖F p x - F q x‖ + ‖F q x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (F p x - F q x) (F q x)
    _ < ε := by linarith

end Bost.Analytic

namespace Bost.Analytic

variable {𝕜 P X V : Type*} [NormedField 𝕜] [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace X] [DiscreteTopology X] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

def sectionPathToFiberPaths (F : C(P, C₀(X, V))) : C₀(X, C(P, V)) where
  toFun x := ⟨fun p => F p x, ((BoundedContinuousFunction.evalCLM 𝕜 x).continuous.comp
    isometry_toBCF.continuous).comp F.continuous⟩
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨D, hD⟩ := exists_uniformSectionTail F.continuous (half_pos hε)
    filter_upwards [D.eventually_cofinite_notMem] with x hx
    rw [dist_zero_right]
    refine ((ContinuousMap.norm_le _ (half_pos hε).le).mpr (fun p => (hD p x hx).le)).trans_lt (half_lt_self hε)

@[simp] theorem sectionPathToFiberPaths_apply (F : C(P, C₀(X, V))) (x : X) (p : P) :
    sectionPathToFiberPaths (𝕜 := 𝕜) F x p = F p x := rfl

def fiberPathsToSectionPath (F : C₀(X, C(P, V))) : C(P, C₀(X, V)) := by
  let T (p : P) (x : X) := F x p
  have hT (x : X) : Continuous (fun p => T p x) := (F x).continuous
  have hbound (p : P) (x : X) : ‖T p x‖ ≤ 1 * ‖F x‖ := by
    rw [one_mul]
    exact (F x).norm_coe_le_norm p
  exact ⟨fun p => HilbertModule.sectionOfNormBound (T p) F 1 (hbound p),
    HilbertModule.continuous_sectionOfNormBound T hT F 1 zero_le_one hbound⟩

@[simp] theorem fiberPathsToSectionPath_apply (F : C₀(X, C(P, V))) (p : P) (x : X) :
    fiberPathsToSectionPath F p x = F x p := rfl

theorem sectionPathToFiberPaths_norm_le (F : C(P, C₀(X, V))) :
    ‖sectionPathToFiberPaths (𝕜 := 𝕜) F‖ ≤ ‖F‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr fun x =>
    (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun p =>
      ((F p).toBCF.norm_coe_le_norm x).trans (F.norm_coe_le_norm p)

theorem fiberPathsToSectionPath_norm_le (F : C₀(X, C(P, V))) : ‖fiberPathsToSectionPath F‖ ≤ ‖F‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun p =>
    (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr fun x =>
      ((F x).norm_coe_le_norm p).trans (F.toBCF.norm_coe_le_norm x)

def sectionPathEquiv : C(P, C₀(X, V)) ≃ₗᵢ[𝕜] C₀(X, C(P, V)) where
  toFun := sectionPathToFiberPaths (𝕜 := 𝕜)
  invFun := fiberPathsToSectionPath
  left_inv _ := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  right_inv _ := ZeroAtInftyContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl
  norm_map' F := le_antisymm (sectionPathToFiberPaths_norm_le (𝕜 := 𝕜) F) (by
    have h := fiberPathsToSectionPath_norm_le (sectionPathToFiberPaths (𝕜 := 𝕜) F)
    have he : fiberPathsToSectionPath (sectionPathToFiberPaths (𝕜 := 𝕜) F) = F :=
      ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
    rw [he] at h
    exact h)

end Bost.Analytic

namespace Bost.Analytic

open ContinuousLinearMap

variable {𝕜 X V W : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X] [DiscreteTopology X]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

def sectionMapCLM (T : V →L[𝕜] W) : C₀(X, V) →L[𝕜] C₀(X, W) := by
  let F : C₀(X, V) →ₗ[𝕜] C₀(X, W) :=
    { toFun := fun v => HilbertModule.sectionOfNormBound (fun x => T (v x)) v ‖T‖ fun x => T.le_opNorm (v x)
      map_add' v w := ZeroAtInftyContinuousMap.ext fun x => map_add T (v x) (w x)
      map_smul' r v := ZeroAtInftyContinuousMap.ext fun x => map_smul T r (v x) }
  refine F.mkContinuous ‖T‖ fun v => (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg T) (norm_nonneg v))).mpr ?_
  intro x
  exact (T.le_opNorm (v x)).trans (mul_le_mul_of_nonneg_left (v.toBCF.norm_coe_le_norm x) (norm_nonneg T))

@[simp] theorem sectionMapCLM_apply (T : V →L[𝕜] W) (v : C₀(X, V)) (x : X) :
    sectionMapCLM T v x = T (v x) := rfl

theorem denseRange_sectionMapCLM (T : V →L[𝕜] W) (hT : DenseRange T) :
    DenseRange (sectionMapCLM (X := X) T) := by
  classical
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨D, hD⟩ := exists_cutInducedRows_close f (show 0 < ε / 3 by positivity)
  choose v hv using fun x : X => Metric.mem_closure_iff.mp (hT (f x)) (ε / 3) (by positivity)
  choose u hu using fun x => (hv x).1
  let g : C₀(X, V) := ∑ x ∈ D, HilbertModule.singletonSection x (u x)
  have hg (y : X) : g y = if y ∈ D then u y else 0 := by
    let ev : C₀(X, V) →+ V := ⟨⟨fun z => z y, rfl⟩, fun _ _ => rfl⟩
    change ev (∑ x ∈ D, HilbertModule.singletonSection x (u x)) = _
    rw [map_sum]
    simp only [show ∀ x, ev (HilbertModule.singletonSection x (u x)) = if y = x then u x else 0 from fun _ => rfl,
      Finset.sum_ite_eq]
  have hgap : ‖cutInducedRows D f - sectionMapCLM T g‖ ≤ ε / 3 := by
    apply (BoundedContinuousFunction.norm_le (show 0 ≤ ε / 3 by positivity)).mpr
    intro x
    change ‖cutInducedRows D f x - T (g x)‖ ≤ ε / 3
    rw [cutInducedRows_apply, hg]
    by_cases hx : x ∈ D
    · simpa only [ite_eq_left hx, hu x, ← dist_eq_norm] using (hv x).2.le
    · simpa only [ite_eq_right hx, map_zero, sub_zero, norm_zero] using (show 0 ≤ ε / 3 by positivity)
  refine ⟨sectionMapCLM T g, ⟨g, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  calc
    _ ≤ ‖f - cutInducedRows D f‖ + ‖cutInducedRows D f - sectionMapCLM T g‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith

end Bost.Analytic
