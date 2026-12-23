module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

open Filter Topology TopologicalSpace Set
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.Lifting

theorem exists_subordinate_partition {X M : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [NormedAddCommGroup M] (S : Finset C₀(X, M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Set X) (n : ℕ) (y : Fin n → X) (φ : Fin n → C(X, ℝ)),
      (∀ j x, 0 ≤ φ j x) ∧ (∀ x, ∑ j, φ j x ≤ 1) ∧ (∀ x ∈ K, ∑ j, φ j x = 1) ∧
      (∀ j, HasCompactSupport (φ j)) ∧ (∀ x ∉ K, ∀ f ∈ S, ‖f x‖ < ε / 3) ∧
      (∀ j x, φ j x ≠ 0 → ∀ f ∈ S, ‖f x - f (y j)‖ < ε / 3) ∧ (n = 0 → K = ∅) := by
  classical
  have hsmall : ∀ᶠ x in cocompact X, ∀ f ∈ S, ‖f x‖ < ε / 3 := by
    rw [eventually_all_finset]
    intro f _
    have h := (tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty f))
    exact h.eventually_lt_const (by positivity)
  obtain ⟨K, hK, hKS⟩ := mem_cocompact.mp hsmall
  let U (y : X) : Set X := {z | ∀ f ∈ S, ‖f z - f y‖ < ε / 3}
  have hU (y : X) : U y ∈ 𝓝 y := by
    change ∀ᶠ z in 𝓝 y, ∀ f ∈ S, ‖f z - f y‖ < ε / 3
    rw [eventually_all_finset]
    intro f _
    have h := tendsto_iff_norm_sub_tendsto_zero.mp ((map_continuous f).tendsto y)
    exact h.eventually_lt_const (by positivity)
  obtain ⟨T, _, hTK⟩ := hK.elim_nhds_subcover (fun y => interior (U y))
    fun y _ => interior_mem_nhds.mpr (hU y)
  set n := T.card with hn
  let y (j : Fin n) : X := (T.equivFin.symm j).1
  have hcover : K ⊆ ⋃ j, interior (U (y j)) := by
    refine hTK.trans fun z hz => ?_
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hz
    refine mem_iUnion.mpr ⟨T.equivFin ⟨t, ht⟩, ?_⟩
    simpa [y] using hzt
  obtain ⟨φ, hφs, hφc⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hK
    (fun j => interior (U (y j))) (fun _ => isOpen_interior) (locallyFinite_of_finite _) hcover
  have hφ0 (j : Fin n) (x : X) : 0 ≤ φ j x := φ.nonneg j x
  have hφ1 (x : X) : ∑ j, φ j x ≤ 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact φ.sum_le_one x
  have hφK (x : X) (hx : x ∈ K) : ∑ j, φ j x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact φ.sum_eq_one hx
  refine ⟨K, n, y, φ, hφ0, hφ1, hφK, hφc, fun x hx f hf => hKS hx f hf, fun j x h0 f hf => ?_,
    fun hn0 => ?_⟩
  · have hx : x ∈ U (y j) := interior_subset (hφs j (subset_tsupport _ h0))
    exact hx f hf
  · have : IsEmpty (Fin n) := by
      rw [hn0]
      infer_instance
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨j, _⟩ := mem_iUnion.mp (hcover hx)
    exact isEmptyElim j

end Bost.Amenable.HigsonKasparov.Lifting
