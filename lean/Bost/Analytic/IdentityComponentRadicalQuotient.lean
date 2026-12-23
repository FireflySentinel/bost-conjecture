module

public import Bost.Analytic.ConnectedSolvableRadical
public import Bost.Analytic.IdentityComponentCenterQuotient
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section

noncomputable section
open Set Topology

namespace Bost.Analytic

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

local notation "J" => identityComponent L

def insideIdentityComponent (R : Subgroup J) : Subgroup L := R.map (identityComponent L).subtype

theorem isClosed_insideIdentityComponent (R : Subgroup J) (hR : IsClosed (R : Set J)) :
    IsClosed (insideIdentityComponent R : Set L) :=
  (identityComponentClosed L).isClosedEmbedding_subtypeVal.isClosedMap (R : Set J) hR

theorem isConnected_insideIdentityComponent (R : Subgroup J) (hR : IsConnected (R : Set J)) :
    IsConnected (insideIdentityComponent R : Set L) :=
  hR.image Subtype.val continuous_subtype_val.continuousOn

theorem isSolvable_insideIdentityComponent (R : Subgroup J) [Group.IsSolvable R] :
    Group.IsSolvable (insideIdentityComponent R) := by
  let f : R →* insideIdentityComponent R :=
    ((identityComponent L).subtype.comp R.subtype).codRestrict _ fun x => ⟨x, x.property, rfl⟩
  exact Group.isSolvable_of_surjective (f := f) (by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩)

theorem normal_insideIdentityComponent_of_greatest {R : Subgroup J}
    (hR : IsConnectedSolvableNormal R) (hmax : ∀ U, IsConnectedSolvableNormal U → U ≤ R) :
    (insideIdentityComponent R).Normal :=
  normal_map_greatest_connectedSolvableNormal J hR hmax

variable [LocallyConnectedSpace L] (R : Subgroup (identityComponent L)) [R.Normal] [(insideIdentityComponent R).Normal]

local notation "Q" => L ⧸ insideIdentityComponent R

def quotientOnIdentityComponent : J →* identityComponent Q :=
  ((QuotientGroup.mk' (insideIdentityComponent R)).comp (identityComponent L).subtype).codRestrict _
    fun x => mapsTo_identityComponent L (QuotientGroup.mk' (insideIdentityComponent R))
      QuotientGroup.continuous_mk x.property

omit [R.Normal] in
theorem quotientOnIdentityComponent_surjective : Function.Surjective (quotientOnIdentityComponent R) := by
  intro x
  have h : x.val ∈ (identityComponent L).map (QuotientGroup.mk' (insideIdentityComponent R)) :=
    (map_identityComponent_of_isOpenMap (QuotientGroup.mk' (insideIdentityComponent R))
      QuotientGroup.continuous_mk QuotientGroup.isOpenMap_coe).symm ▸ x.property
  obtain ⟨y, hy, he⟩ := h
  exact ⟨⟨y, hy⟩, Subtype.ext he⟩

omit [LocallyConnectedSpace L] [R.Normal] in
theorem continuous_quotientOnIdentityComponent : Continuous (quotientOnIdentityComponent R) :=
  (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _

omit [R.Normal] in
theorem isOpenMap_quotientOnIdentityComponent : IsOpenMap (quotientOnIdentityComponent R) := by
  have hJ : IsOpen (J : Set L) := isOpen_connectedComponent
  have hq : IsOpenMap (fun j : J => (j.val : Q)) :=
    QuotientGroup.isOpenMap_coe.comp hJ.isOpenEmbedding_subtypeVal.isOpenMap
  exact hq.codRestrict fun j => (quotientOnIdentityComponent R j).property

omit [LocallyConnectedSpace L] [R.Normal] in
theorem ker_quotientOnIdentityComponent : (quotientOnIdentityComponent R).ker = R := by
  ext x
  change quotientOnIdentityComponent R x = 1 ↔ x ∈ R
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := (QuotientGroup.eq_one_iff x.val).mp (congrArg Subtype.val hx)
    exact (Subtype.ext hxy : y = x) ▸ hy
  · intro hx
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff x.val).mpr ⟨x, hx, rfl⟩

def radicalComponentQuotientEquiv : (J ⧸ R) ≃* identityComponent Q :=
  (QuotientGroup.quotientMulEquivOfEq (ker_quotientOnIdentityComponent R).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (quotientOnIdentityComponent R) (quotientOnIdentityComponent_surjective R))

@[simp] theorem radicalComponentQuotientEquiv_mk (j : J) :
    (radicalComponentQuotientEquiv R (QuotientGroup.mk j)).val = (j.val : Q) := rfl

def radicalComponentQuotientHomeomorph : (J ⧸ R) ≃ₜ identityComponent Q := by
  let e := radicalComponentQuotientEquiv R
  apply e.toEquiv.toHomeomorphOfContinuousOpen
  · apply (QuotientGroup.isQuotientMap_mk R).continuous_iff.mpr
    exact continuous_quotientOnIdentityComponent R
  · intro U hU
    change IsOpen (e '' U)
    have h : e '' U = quotientOnIdentityComponent R '' ((QuotientGroup.mk : J → J ⧸ R) ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
        exact ⟨x, hz, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨QuotientGroup.mk x, hx, rfl⟩
    rw [h]
    exact isOpenMap_quotientOnIdentityComponent R _ (hU.preimage QuotientGroup.continuous_mk)

end Bost.Analytic
