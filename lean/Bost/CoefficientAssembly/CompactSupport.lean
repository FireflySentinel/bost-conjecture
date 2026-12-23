module

public import Bost.Proper.Weak

@[expose] public section

noncomputable section
open scoped Classical Topology

namespace Bost.Proper
variable {G : Type*} [Group G]

theorem compact_support_bounded {S : Set (Simplex G)} (hS : IsCompact S) :
    ∃ F : Finset G, ∀ x ∈ S, x.val.val.support ⊆ (F : Set G) := by
  by_contra h
  have hbad (F : Finset G) : ∃ x ∈ S, ∃ g, g ∈ x.val.val.support ∧ g ∉ F := by
    by_contra hn
    exact h ⟨F, fun x hx g hg => Classical.byContradiction fun hm => hn ⟨x, hx, g, hg, hm⟩⟩
  choose p hp g hg hnot using hbad
  let F : ℕ → Finset G := fun n =>
    Nat.iterate (fun D => D ∪ (p D).val.finite_supp.toFinset) n ∅
  have hsucc (n : ℕ) : F (n+1) = F n ∪ (p (F n)).val.finite_supp.toFinset :=
    Function.iterate_succ_apply' _ _ _
  have hF : Monotone F := monotone_nat_of_le_succ fun n => by
    rw [hsucc]
    exact Finset.subset_union_left
  let x : ℕ → Simplex G := p ∘ F
  let a : ℕ → G := g ∘ F
  have ha_mem (n : ℕ) : a n ∈ (x n).val.val.support := hg (F n)
  have ha_not (n : ℕ) : a n ∉ F n := hnot (F n)
  have ha_in (n m : ℕ) (hnm : n < m) : a n ∈ F m := by
    apply hF (Nat.succ_le_of_lt hnm)
    rw [hsucc]
    exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr (ha_mem n))
  have hinj_a : Function.Injective a := by
    intro n m he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hnm | hmn
    · exact ha_not m (he ▸ ha_in n m hnm)
    · exact ha_not n (he.symm ▸ ha_in m n hmn)
  have hinj_x : Function.Injective x := by
    have hne : ∀ k l, k < l → x k ≠ x l := by
      intro k l hkl hx
      have hm : a l ∈ (x k).val.val.support := hx ▸ ha_mem l
      exact ha_not l (hF (Nat.succ_le_of_lt hkl) (by
        rw [hsucc]
        exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hm)))
    intro n m he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hnm | hmn
    · exact hne n m hnm he
    · exact hne m n hmn he.symm
  let D := Set.range x
  have closed_subsets (T : Set (Simplex G)) (hTD : T ⊆ D) : IsClosed T := by
    apply realizes.isClosed_preimage.mp
    rw [isClosed_sigma_iff]
    intro F'
    let r : Face F' → Simplex G := fun q => ⟨q.val⟩
    have hr : Function.Injective r := fun _ _ e => Subtype.ext (congrArg Simplex.val e)
    have : T2Space (Face F') :=
      T2Space.of_injective_continuous hr (realizes.continuous.comp continuous_sigmaMk)
    apply Set.Finite.isClosed
    have hfin : {n | a n ∈ F'}.Finite := F'.finite_toSet.preimage hinj_a.injOn
    refine ((hfin.image x).preimage hr.injOn).subset ?_
    intro q hq
    obtain ⟨n, hn⟩ := hTD hq
    have he : x n = r q := hn
    refine ⟨n, q.property ?_, he⟩
    change a n ∈ (r q).val.val.support
    rw [← he]
    exact ha_mem n
  have hsub : D ⊆ S := by rintro z ⟨n, rfl⟩; exact hp (F n)
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (hS.of_isClosed_subset (closed_subsets D (Set.Subset.refl _)) hsub)
  have : DiscreteTopology D := discreteTopology_iff_isOpen_singleton.mpr fun d => by
    have hT : IsClosed (Subtype.val '' (({d} : Set D)ᶜ)) :=
      closed_subsets _ (by rintro _ ⟨z, _, rfl⟩; exact z.property)
    have hh : IsClosed (({d} : Set D)ᶜ) := by
      have he : Subtype.val ⁻¹' (Subtype.val '' (({d} : Set D)ᶜ)) = ({d} : Set D)ᶜ := by
        ext z
        constructor
        · rintro ⟨w, hw, hz⟩
          exact Subtype.val_injective hz ▸ hw
        · intro hz
          exact ⟨z, hz, rfl⟩
      exact he ▸ hT.preimage continuous_subtype_val
    simpa only [compl_compl] using hh.isOpen_compl
  have : Finite D := finite_of_compact_of_discrete
  have : Finite ℕ := Finite.of_injective (fun n => (⟨x n, n, rfl⟩ : D))
    (fun _ _ hxy => hinj_x (congrArg Subtype.val hxy))
  exact not_finite ℕ

theorem continuous_support_bounded {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {f : Z → Simplex G} (hf : Continuous f) :
    ∃ F : Finset G, ∀ z, (f z).val.val.support ⊆ (F : Set G) := by
  obtain ⟨F, hF⟩ := compact_support_bounded (isCompact_range hf)
  exact ⟨F, fun z => hF (f z) (Set.mem_range_self z)⟩

end Bost.Proper
