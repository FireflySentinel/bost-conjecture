module

public import Bost.LieQuotient.Yamabe.SubgroupTrapping
public import Bost.LieQuotient.PeterWeyl.Main

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace Bost.LieQuotient

universe u

theorem exists_compact_trap (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] :
    ∃ N : Subgroup G, IsCompact (N : Set G) ∧
      (Subgroup.normalizer (N : Set G) : Set G) ∈ 𝓝 (1 : G) ∧
      ∃ W ∈ 𝓝 (1 : G), ∀ S : Subgroup G, (S : Set G) ⊆ W * (N : Set G) → S ≤ N := by
  obtain ⟨K, hKc, hK1⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V₀, hV₀, hV₀K⟩ := subgroup_trapping hK1
  set V := interior V₀ with hVdef
  have hVo : IsOpen V := isOpen_interior
  have hV1 : (1 : G) ∈ V := mem_interior_iff_mem_nhds.mpr hV₀
  have hVsub : smallSubgroupUnion V ⊆ smallSubgroupUnion V₀ :=
    SubgroupTrapping.smallSubgroupUnion_mono interior_subset
  set L := Subgroup.closure (smallSubgroupUnion V) with hLdef
  have hLK : (L : Set G) ⊆ K := fun x hx => hV₀K (Subgroup.closure_mono hVsub hx)
  set HT := L.topologicalClosure with hHTdef
  have hHTK : (HT : Set G) ⊆ K := by
    rw [Subgroup.topologicalClosure_coe]
    exact closure_minimal hLK hKc.isClosed
  have hHTc : IsCompact (HT : Set G) :=
    hKc.of_isClosed_subset (Subgroup.isClosed_topologicalClosure L) hHTK
  have : CompactSpace HT := isCompact_iff_compactSpace.mp hHTc
  have : SecondCountableTopology HT :=
    TopologicalSpace.Subtype.secondCountableTopology (HT : Set G)
  obtain ⟨N₀, hN₀n, hN₀c, hN₀V, B, hB, hBS⟩ :=
    compact_exists_normal_noSmallSubgroups HT {h : HT | (h : G) ∈ V}
      ((hVo.preimage continuous_subtype_val).mem_nhds (by simpa using hV1))
  set N : Subgroup G := N₀.map HT.subtype with hNdef
  have hNc : IsCompact (N : Set G) := by
    rw [hNdef, Subgroup.coe_map]
    exact hN₀c.isCompact.image continuous_subtype_val
  have hPo : IsOpen ((QuotientGroup.mk : HT → HT ⧸ N₀) ⁻¹' interior B) :=
    isOpen_interior.preimage QuotientGroup.continuous_mk
  obtain ⟨O, hOo, hOP⟩ := isOpen_induced_iff.mp hPo
  have hB1 : (1 : HT ⧸ N₀) ∈ interior B := mem_interior_iff_mem_nhds.mpr hB
  have hNX : (N : Set G) ⊆ V ∩ O := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hN₀V hx, ?_⟩
    have hxP : x ∈ (QuotientGroup.mk : HT → HT ⧸ N₀) ⁻¹' interior B := by
      simp only [mem_preimage]
      rw [(QuotientGroup.eq_one_iff x).mpr hx]
      exact hB1
    rw [← hOP] at hxP
    exact hxP
  have key : ∀ T : Subgroup G, (T : Set G) ⊆ V ∩ O → T ≤ N := by
    intro T hT t ht
    have htL : t ∈ HT := L.le_topologicalClosure (Subgroup.subset_closure (by
      simp only [smallSubgroupUnion, mem_iUnion]
      exact ⟨T, fun x hx => (hT hx).1, ht⟩))
    have hmap : (((T.subgroupOf HT).map (QuotientGroup.mk' N₀) : Subgroup (HT ⧸ N₀)) :
        Set (HT ⧸ N₀)) ⊆ B := by
      rintro _ ⟨x, hx, rfl⟩
      have hxO : (x : G) ∈ O := (hT (Subgroup.mem_subgroupOf.mp hx)).2
      have hxP : x ∈ (Subtype.val ⁻¹' O : Set HT) := hxO
      rw [hOP] at hxP
      exact interior_subset hxP
    have hbot := hBS _ hmap
    have hmem : (⟨t, htL⟩ : HT) ∈ N₀ := by
      have h1 : QuotientGroup.mk' N₀ (⟨t, htL⟩ : HT) ∈
          (T.subgroupOf HT).map (QuotientGroup.mk' N₀) :=
        ⟨_, Subgroup.mem_subgroupOf.mpr ht, rfl⟩
      rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply] at h1
      exact (QuotientGroup.eq_one_iff _).mp h1
    exact ⟨⟨t, htL⟩, hmem, rfl⟩
  have hXo : IsOpen (V ∩ O) := hVo.inter hOo
  have hA : ∀ᶠ g in 𝓝 (1 : G), ∀ n ∈ (N : Set G), g * n * g⁻¹ ∈ V ∩ O ∧ g * n ∈ V ∩ O := by
    apply hNc.eventually_forall_of_forall_eventually
    intro n hn
    have hnX : n ∈ V ∩ O := hNX hn
    have h1 : Tendsto (fun z : G × G => z.1 * z.2 * z.1⁻¹) (𝓝 ((1 : G), n)) (𝓝 n) := by
      have hc : Continuous fun z : G × G => z.1 * z.2 * z.1⁻¹ := by fun_prop
      simpa using hc.tendsto ((1 : G), n)
    have h2 : Tendsto (fun z : G × G => z.1 * z.2) (𝓝 ((1 : G), n)) (𝓝 n) := by
      have hc : Continuous fun z : G × G => z.1 * z.2 := by fun_prop
      simpa using hc.tendsto ((1 : G), n)
    exact (h1.eventually (hXo.mem_nhds hnX)).and (h2.eventually (hXo.mem_nhds hnX))
  set A := {g : G | ∀ n ∈ (N : Set G), g * n * g⁻¹ ∈ V ∩ O ∧ g * n ∈ V ∩ O} with hAdef
  have hA' : A ∈ 𝓝 (1 : G) := hA
  have hconj : ∀ g ∈ A, ∀ n ∈ N, g * n * g⁻¹ ∈ N := by
    intro g hg n hn
    refine key (N.map (MulAut.conj g).toMonoidHom) ?_ ⟨n, hn, rfl⟩
    rintro _ ⟨m, hm, rfl⟩
    exact (hg m hm).1
  refine ⟨N, hNc, ?_, A ∩ A⁻¹, inter_mem hA' (inv_mem_nhds_one G hA'), ?_⟩
  · refine mem_of_superset (inter_mem hA' (inv_mem_nhds_one G hA')) ?_
    rintro g ⟨hg, hg'⟩
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    intro h
    refine ⟨hconj g hg h, fun hh => ?_⟩
    have := hconj g⁻¹ hg' _ hh
    simpa [mul_assoc] using this
  · intro S hS s hs
    obtain ⟨a, ha, n, hn, rfl⟩ := hS hs
    exact key S (fun x hx => by
      obtain ⟨a', ha', n', hn', rfl⟩ := hS hx
      exact (ha'.1 n' hn').2) hs

end Bost.LieQuotient
