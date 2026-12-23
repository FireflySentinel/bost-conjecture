module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public section
open Set Filter Topology
open scoped Pointwise

namespace Bost.Analytic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem isProperMap_compactCosetProjection (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    IsProperMap (QuotientGroup.mk : G → G ⧸ K) := by
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨QuotientGroup.continuous_mk, QuotientGroup.isClosedMap_coe hK, ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← image_singleton, QuotientGroup.preimage_image_mk_eq_mul]
  exact isCompact_singleton.mul hK

theorem isCompact_preimage_compactCosetProjection (K : Subgroup G) (hK : IsCompact (K : Set G))
    {D : Set (G ⧸ K)} (hD : IsCompact D) : IsCompact ((QuotientGroup.mk : G → G ⧸ K) ⁻¹' D) :=
  (isProperMap_compactCosetProjection K hK).isCompact_preimage hD

theorem map_cocompact_compactCosetProjection (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    Filter.map (QuotientGroup.mk : G → G ⧸ K) (cocompact G) = cocompact (G ⧸ K) := by
  let q : G → G ⧸ K := QuotientGroup.mk
  apply le_antisymm
  · change Tendsto q (cocompact G) (cocompact (G ⧸ K))
    apply hasBasis_cocompact.tendsto_right_iff.mpr
    intro D hD
    exact (isCompact_preimage_compactCosetProjection K hK hD).compl_mem_cocompact
  · calc
      cocompact (G ⧸ K) = Filter.map q (Filter.comap q (cocompact (G ⧸ K))) :=
        (Filter.map_comap_of_surjective (f := q) QuotientGroup.mk_surjective (cocompact (G ⧸ K))).symm
      _ ≤ Filter.map q (cocompact G) := Filter.map_mono (Filter.comap_cocompact_le QuotientGroup.continuous_mk)

theorem properSMul_compactCoset [T2Space G] [LocallyCompactSpace G] (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    ProperSMul G (G ⧸ K) := by
  let : IsClosed (K : Set G) := hK.isClosed
  let q : G → G ⧸ K := QuotientGroup.mk
  let F (z : G × (G ⧸ K)) : (G ⧸ K) × (G ⧸ K) := (z.1 • z.2, z.2)
  have hF : Continuous F := continuous_smul.prodMk continuous_snd
  refine ⟨isProperMap_iff_isCompact_preimage.mpr ⟨hF, fun D hD => ?_⟩⟩
  let A : Set G := q ⁻¹' (Prod.fst '' D)
  let B : Set G := q ⁻¹' (Prod.snd '' D)
  have hA : IsCompact A := isCompact_preimage_compactCosetProjection K hK (hD.image continuous_fst)
  have hB : IsCompact B := isCompact_preimage_compactCosetProjection K hK (hD.image continuous_snd)
  refine ((hA.mul hB.inv).prod (hD.image continuous_snd)).of_isClosed_subset (hD.isClosed.preimage hF) ?_
  rintro ⟨g, x⟩ hz
  change F (g, x) ∈ D at hz
  change (g, x) ∈ (A * B⁻¹) ×ˢ (Prod.snd '' D)
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective x
  have hr : q r ∈ Prod.snd '' D := ⟨F (g, q r), hz, rfl⟩
  have hgr : q (g * r) ∈ Prod.fst '' D := ⟨F (g, q r), hz, rfl⟩
  have hr' : r⁻¹ ∈ B⁻¹ := by
    rw [Set.mem_inv, inv_inv]
    exact hr
  exact ⟨⟨g * r, hgr, r⁻¹, hr', mul_inv_cancel_right _ _⟩, hr⟩

end Bost.Analytic
