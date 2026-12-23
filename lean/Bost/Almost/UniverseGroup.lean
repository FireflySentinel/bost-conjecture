module

public import Bost.Criterion.Universal.SmallGroup
public import Bost.LocallyCompact.CompactQuotientPullback
public import Bost.MeyerNest.WeaklyContractible

@[expose] public noncomputable section

open Bost.Analytic Bost.Criterion.Universal Bost.KK
open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Bost.Almost

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

local instance : Small.{0} G := small_secondCountable G

abbrev smallGroup : Type := Shrink.{0} G

abbrev smallGroupTo : smallGroup G →* G := (Shrink.mulEquiv (α := G)).toMonoidHom

abbrev smallGroupFrom : G →* smallGroup G := (Shrink.mulEquiv (α := G)).symm.toMonoidHom

omit [LocallyCompactSpace G] in
theorem continuous_smallGroupTo : Continuous (smallGroupTo G) :=
  (Shrink.homeomorph G).symm.continuous

omit [LocallyCompactSpace G] in
theorem continuous_smallGroupFrom : Continuous (smallGroupFrom G) :=
  (Shrink.homeomorph G).continuous

omit [LocallyCompactSpace G] in
theorem smallGroup_comap_connected :
    (Subgroup.connectedComponentOfOne G).comap (smallGroupTo G) =
      Subgroup.connectedComponentOfOne (smallGroup G) := by
  ext x
  constructor
  · intro hx
    have h := (continuous_smallGroupFrom G).mapsTo_connectedComponent (1:G)
    have hx' := h (show (smallGroupTo G) x ∈ connectedComponent (1:G) from hx)
    change x ∈ connectedComponent (1 : smallGroup G)
    simpa only [smallGroupTo,smallGroupFrom,MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply,map_one] using hx'
  · intro hx
    have h := (continuous_smallGroupTo G).mapsTo_connectedComponent (1:smallGroup G)
    have hx' := h (show x ∈ connectedComponent (1:smallGroup G) from hx)
    change smallGroupTo G x ∈ connectedComponent (1 : G)
    simpa only [map_one] using hx'

instance smallGroup_compactConnectedQuotient
    [CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G)] :
    CompactSpace (smallGroup G ⧸ Subgroup.connectedComponentOfOne (smallGroup G)) := by
  rw [← smallGroup_comap_connected G]
  exact (comapCosetHomeomorph (smallGroupTo G) (Subgroup.connectedComponentOfOne G)
    (continuous_smallGroupTo G) (Shrink.homeomorph G).symm.isOpenMap
    (Shrink.mulEquiv (α := G)).surjective).symm.compactSpace

abbrev smallGroupObject (N : Obj.{u} ℂ G) : Obj.{u} ℂ (smallGroup G) :=
  N.pullback (smallGroupTo G) (continuous_smallGroupTo G)

theorem weaklyContractible_pullback {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    (N : Obj.{u} ℂ G) (hN : MeyerNest.WeaklyContractible N) (q : H →* G) (hq : Continuous q) :
    MeyerNest.WeaklyContractible (N.pullback q hq) := by
  intro K hK
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  let K' := K.map q
  have hK' : IsCompact (K' : Set G) := hK.image hq
  let : LocallyCompactSpace K' := hK'.isClosed.locallyCompactSpace
  let f : K →* K' :=
    { toFun := fun k => ⟨q k,⟨k,k.property,rfl⟩⟩
      map_one' := Subtype.ext (map_one q)
      map_mul' k l := Subtype.ext (map_mul q (k : H) (l : H)) }
  have hf : Continuous f := (hq.comp continuous_subtype_val).subtype_mk _
  exact (KK.pullback f hf).map_isZero (hN.isZero K' hK')

theorem weaklyContractible_smallGroup (N : Obj.{u} ℂ G) (hN : MeyerNest.WeaklyContractible N) :
    MeyerNest.WeaklyContractible (smallGroupObject G N) :=
  weaklyContractible_pullback G N hN (smallGroupTo G) (continuous_smallGroupTo G)

theorem weaklyContractible_restrict_closed (N : Obj.{u} ℂ G)
    (hN : MeyerNest.WeaklyContractible N) (L : Subgroup G) [LocallyCompactSpace L] :
    MeyerNest.WeaklyContractible (N.res L) :=
  weaklyContractible_pullback G N hN L.subtype continuous_subtype_val

end Bost.Almost
