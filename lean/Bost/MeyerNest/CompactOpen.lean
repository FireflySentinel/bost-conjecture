module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Set.Countable

@[expose] public section

namespace Bost.MeyerNest

open TopologicalSpace Set

theorem countable_setOf_isCompact_isOpen (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] : {U : Set X | IsCompact U ∧ IsOpen U}.Countable := by
  have hB := isBasis_countableBasis X
  refine ((countable_ofPred_finite_subset (countable_countableBasis X)).image
    (fun t => ⋃₀ t)).mono ?_
  rintro U ⟨hUc, hUo⟩
  have hcov : U ⊆ ⋃ i ∈ {s ∈ countableBasis X | s ⊆ U}, id i := by
    intro x hx
    rw [hB.open_eq_sUnion' hUo] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    exact mem_biUnion hs hxs
  obtain ⟨b', hb'B, hb'f, hcover⟩ :=
    hUc.elim_finite_subcover_image (fun i hi => hB.isOpen hi.1) hcov
  refine ⟨b', ⟨hb'f, fun s hs => (hb'B hs).1⟩, subset_antisymm ?_ ?_⟩
  · rintro x ⟨s, hs, hxs⟩
    exact (hb'B hs).2 hxs
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp (hcover hx)
    exact ⟨s, hs, hxs⟩

end Bost.MeyerNest
