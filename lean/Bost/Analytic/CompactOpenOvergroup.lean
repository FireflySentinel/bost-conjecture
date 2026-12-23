module

public import Bost.Analytic.ComponentQuotient
public import Mathlib.Tactic.Group

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace Bost.Analytic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_compactOpenSubgroup_overgroup (K : Subgroup G) (hK : IsCompact (K : Set G))
    (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    ∃ V : OpenSubgroup G, K ≤ V.toSubgroup ∧ IsCompact (V : Set G) := by
  let V : Subgroup G := ⨅ k : K, U.toSubgroup.comap (MulAut.conj (k : G)).toMonoidHom
  have memV (x : G) : x ∈ V ↔ ∀ k ∈ K, k * x * k⁻¹ ∈ U := by
    rw [Subgroup.mem_iInf]
    exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.property⟩
  have hVle : (V : Set G) ⊆ U := by
    intro x hx
    change x ∈ U
    simpa only [one_mul, inv_one, mul_one] using (memV x).mp hx 1 K.one_mem
  have hVo : IsOpen (V : Set G) := V.isOpen_of_mem_nhds (g := 1) <| by
    have hN : ∀ᶠ x : G in 𝓝 1, ∀ k ∈ K, k * x * k⁻¹ ∈ U := by
      apply hK.eventually_forall_of_forall_eventually
      intro k hk
      have hc : ContinuousAt (fun p : G × G => p.2 * p.1 * p.2⁻¹) (1, k) :=
        ((continuous_snd.mul continuous_fst).mul continuous_snd.inv).continuousAt
      apply hc (U.isOpen.mem_nhds ?_)
      simpa only [mul_one, mul_inv_cancel] using (show (1 : G) ∈ (U : Set G) from U.one_mem)
    exact hN.mono fun x hx => (memV x).mpr hx
  let Vopen : OpenSubgroup G := ⟨V, hVo⟩
  have hVc : IsCompact (V : Set G) := hU.of_isClosed_subset Vopen.isClosed hVle
  have hconj (k : G) (hk : k ∈ K) (x : G) (hx : x ∈ V) : k * x * k⁻¹ ∈ V := by
    apply (memV _).mpr
    intro j hj
    have h := (memV x).mp hx (j * k) (K.mul_mem hj hk)
    rw [show j * (k * x * k⁻¹) * j⁻¹ = (j * k) * x * (j * k)⁻¹ by
      rw [mul_inv_rev]; group]
    exact h
  let W : Subgroup G :=
    { carrier := (K : Set G) * (V : Set G)
      one_mem' := ⟨1, K.one_mem, 1, V.one_mem, one_mul _⟩
      mul_mem' := by
        rintro _ _ ⟨k, hk, v, hv, rfl⟩ ⟨l, hl, w, hw, rfl⟩
        exact ⟨k * l, K.mul_mem hk hl, (l⁻¹ * v * l) * w,
          V.mul_mem (by simpa only [inv_inv] using hconj l⁻¹ (K.inv_mem hl) v hv) hw, by group⟩
      inv_mem' := by
        rintro _ ⟨k, hk, v, hv, rfl⟩
        exact ⟨k⁻¹, K.inv_mem hk, k * v⁻¹ * k⁻¹, hconj k hk _ (V.inv_mem hv), by group⟩ }
  have hWo : IsOpen (W : Set G) := W.isOpen_of_mem_nhds (g := 1) <| by
    filter_upwards [hVo.mem_nhds (show (1 : G) ∈ (V : Set G) from V.one_mem)] with x hx
    exact ⟨1, K.one_mem, x, hx, one_mul x⟩
  exact ⟨⟨W, hWo⟩, fun k hk => ⟨k, hk, 1, V.one_mem, mul_one k⟩, hK.mul hVc⟩

theorem countable_compactOpen_sets (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    {U : Set X | IsCompact U ∧ IsOpen U}.Countable := by
  let b := TopologicalSpace.countableBasis X
  have hb := TopologicalSpace.isBasis_countableBasis X
  refine ((Set.countable_ofPred_finite_subset (TopologicalSpace.countable_countableBasis X)).image sUnion).mono ?_
  rintro U ⟨hUc, hUo⟩
  let c : Set (Set X) := {V | V ∈ b ∧ V ⊆ U}
  have hcover : U ⊆ ⋃ V ∈ c, V := by
    intro x hx
    obtain ⟨V, hV, hxV, hVU⟩ := hb.exists_subset_of_mem_open hx hUo
    exact mem_iUnion₂.mpr ⟨V, ⟨hV, hVU⟩, hxV⟩
  obtain ⟨d, hdc, hd, hUd⟩ := hUc.elim_finite_subcover_image (fun V hV => hb.isOpen hV.1) hcover
  refine ⟨d, ⟨hd, fun V hV => (hdc hV).1⟩, ?_⟩
  rw [sUnion_eq_biUnion]
  exact (iUnion₂_subset fun V hV => (hdc hV).2).antisymm hUd

omit [IsTopologicalGroup G] in
theorem countable_compactOpen_subgroups [SecondCountableTopology G] :
    {U : OpenSubgroup G | IsCompact (U : Set G)}.Countable := by
  refine ((countable_compactOpen_sets G).preimage (f := fun U : OpenSubgroup G => (U : Set G))
    SetLike.coe_injective).mono ?_
  intro U hU
  change IsCompact (U : Set G) ∧ IsOpen (U : Set G)
  exact ⟨hU, U.isOpen⟩

abbrev CompactOpenStage (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  {U : OpenSubgroup (ComponentQuotient G) // IsCompact (U : Set (ComponentQuotient G))}

instance [SecondCountableTopology G] : Countable (CompactOpenStage G) :=
  (countable_compactOpen_subgroups (G := ComponentQuotient G)).to_subtype

theorem exists_compactOpenStage_containing [T2Space G] [LocallyCompactSpace G]
    (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    ∃ U : CompactOpenStage G, K ≤ (liftOpenSubgroup G U.val).toSubgroup := by
  obtain ⟨U, hU⟩ := exists_compactOpenSubgroup (ComponentQuotient G)
  let L := K.map (componentProjection G)
  have hL : IsCompact (L : Set (ComponentQuotient G)) := hK.image (continuous_componentProjection G)
  obtain ⟨V, hLV, hV⟩ := exists_compactOpenSubgroup_overgroup L hL U hU
  exact ⟨⟨V, hV⟩, fun k hk => hLV (show componentProjection G k ∈ L from ⟨k, hk, rfl⟩)⟩

instance compactSpace_componentQuotient_of_compactOpenStage (U : CompactOpenStage G) :
    CompactSpace (ComponentQuotient (liftOpenSubgroup G U.val)) :=
  compactSpace_componentQuotient_lift G U.val U.property

theorem exists_almostConnectedOpenSubgroup_overgroup [T2Space G] [LocallyCompactSpace G]
    (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    ∃ H : OpenSubgroup G, K ≤ H.toSubgroup ∧ CompactSpace (ComponentQuotient H) := by
  obtain ⟨U, hU⟩ := exists_compactOpenStage_containing K hK
  exact ⟨liftOpenSubgroup G U.val, hU, inferInstance⟩

def inclusionIntoCompactOpenStage {K : Subgroup G} (U : CompactOpenStage G)
    (h : K ≤ (liftOpenSubgroup G U.val).toSubgroup) : K →* liftOpenSubgroup G U.val where
  toFun k := ⟨(k : G), h k.property⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem continuous_inclusionIntoCompactOpenStage {K : Subgroup G} (U : CompactOpenStage G)
    (h : K ≤ (liftOpenSubgroup G U.val).toSubgroup) : Continuous (inclusionIntoCompactOpenStage U h) :=
  continuous_subtype_val.subtype_mk _

theorem inclusionIntoCompactOpenStage_comp {K : Subgroup G} (U : CompactOpenStage G)
    (h : K ≤ (liftOpenSubgroup G U.val).toSubgroup) :
    (liftOpenSubgroup G U.val).toSubgroup.subtype.comp (inclusionIntoCompactOpenStage U h) = K.subtype := rfl

end Bost.Analytic
