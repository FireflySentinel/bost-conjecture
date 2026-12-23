module

public import Bost.MeyerNest.WeaklyContractible

@[expose] public section

namespace Bost.LieQuotient

open CategoryTheory Limits

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def subgroupMapEquiv (H : Subgroup G) (K : Subgroup H) : K →* K.map H.subtype where
  toFun x := ⟨((x : H) : G), x.1, x.2, rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem continuous_subgroupMapEquiv (H : Subgroup G) (K : Subgroup H) :
    Continuous (subgroupMapEquiv H K) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem isCompact_map_subtype (H : Subgroup G) (K : Subgroup H) (hK : IsCompact (K : Set H)) :
    IsCompact ((K.map H.subtype : Subgroup G) : Set G) := by
  rw [Subgroup.coe_map]
  exact hK.image continuous_subtype_val

theorem isZero_res_res {N : KK.Obj.{u} 𝕜 G} (H : Subgroup G) [LocallyCompactSpace H]
    (K : Subgroup H) [LocallyCompactSpace K] [LocallyCompactSpace (K.map H.subtype)]
    (h : IsZero ((KK.res (K.map H.subtype)).obj N)) :
    IsZero ((KK.res K).obj ((KK.res H).obj N)) :=
  (KK.pullback (subgroupMapEquiv H K) (continuous_subgroupMapEquiv H K)).map_isZero h

theorem weaklyContractible_res {N : KK.Obj.{u} 𝕜 G} (hN : MeyerNest.WeaklyContractible N)
    (H : Subgroup G) [LocallyCompactSpace H] :
    MeyerNest.WeaklyContractible ((KK.res H).obj N) := by
  rw [MeyerNest.weaklyContractible_iff]
  intro K _ hK
  have hK₀ := isCompact_map_subtype H K hK
  have : LocallyCompactSpace (K.map H.subtype) := hK₀.isClosed.locallyCompactSpace
  exact isZero_res_res H K (hN.isZero _ hK₀)

theorem weaklyContractible_res_openSubgroup {N : KK.Obj.{u} 𝕜 G}
    (hN : MeyerNest.WeaklyContractible N) (H : OpenSubgroup G) :
    letI : LocallyCompactSpace (H : Subgroup G) := H.isOpen.locallyCompactSpace
    MeyerNest.WeaklyContractible ((KK.res (H : Subgroup G)).obj N) :=
  letI : LocallyCompactSpace (H : Subgroup G) := H.isOpen.locallyCompactSpace
  weaklyContractible_res hN H

end Bost.LieQuotient
