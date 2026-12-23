module

public import Bost.Analytic.CompactOpenOvergroup
public import Bost.Analytic.CompactCosetProjection
public import Mathlib.Topology.Algebra.ProperAction.Basic

@[expose] public noncomputable section

open Set Filter Topology
open scoped Pointwise

namespace Bost.LieQuotient

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] [ProperSMul G X]

structure ProperSliceAt (x : X) where
  subgroup : Subgroup G
  compact : IsCompact (subgroup : Set G)
  neighborhood : Set X
  open_neighborhood : IsOpen neighborhood
  mem_neighborhood : x ∈ neighborhood
  invariant : ∀ (g : G) (y : X), y ∈ neighborhood → g • y ∈ neighborhood
  map : neighborhood → G ⧸ subgroup
  continuous_map : Continuous map
  equivariant : ∀ (g : G) (y : X) (hy : y ∈ neighborhood), map ⟨g • y,invariant g y hy⟩ = g • map ⟨y,hy⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [T2Space X] [ContinuousSMul G X] in
theorem isCompact_proper_stabilizer (x : X) : IsCompact (MulAction.stabilizer G x : Set G) := by
  convert ProperSMul.isCompact_setOfPred_inter_nonempty (G := G)
    (isCompact_singleton (x := x)) (isCompact_singleton (x := x)) using 1
  ext g
  simp [MulAction.mem_stabilizer_iff,eq_comm]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [T2Space X] [ContinuousSMul G X] in
theorem exists_open_transporter_set {x : X} (H : Set G) (hopen : IsOpen H)
    (hH : (MulAction.stabilizer G x : Set G) ⊆ H) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ g : G, ∀ y ∈ W, g • y ∈ W → g ∈ H := by
  let F : G × X → X × X := fun z => (z.1 • z.2,z.2)
  let B : Set (X × X) := F '' ((H : Set G)ᶜ ×ˢ (univ : Set X))
  have hF : IsProperMap F := ProperSMul.isProperMap_smul_pair
  have hBc : IsClosed B := hF.isClosedMap _ (hopen.isClosed_compl.prod isClosed_univ)
  have hx : (x,x) ∉ B := by
    rintro ⟨⟨g,y⟩,⟨hg,_⟩,he⟩
    have hy : y=x := congrArg Prod.snd he
    have hge : g • x=x := by simpa only [hy] using congrArg Prod.fst he
    exact hg (hH (MulAction.mem_stabilizer_iff.mpr hge))
  have hnh : Bᶜ ∈ 𝓝 (x,x) := hBc.isOpen_compl.mem_nhds hx
  rw [nhds_prod_eq] at hnh
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hnh
  obtain ⟨U₀,hUsub,hu,hU₀⟩ := mem_nhds_iff.mp hU
  obtain ⟨V₀,hVsub,hv,hV₀⟩ := mem_nhds_iff.mp hV
  refine ⟨U₀∩V₀,hu.inter hv,⟨hU₀,hV₀⟩,fun g y hy hgy => ?_⟩
  by_contra hg
  exact (hUV ⟨hUsub hgy.1,hVsub hy.2⟩) ⟨(g,y),⟨hg,mem_univ _⟩,rfl⟩


omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [T2Space X] [ContinuousSMul G X] in
theorem exists_open_transporter_subset {x : X} (H : OpenSubgroup G)
    (hH : MulAction.stabilizer G x ≤ H.toSubgroup) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ g : G, ∀ y ∈ W, g • y ∈ W → g ∈ H :=
  exists_open_transporter_set (H : Set G) H.isOpen hH

end Bost.LieQuotient
