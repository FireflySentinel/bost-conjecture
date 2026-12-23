module

public import Bost.Analytic.ComponentQuotient
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

open Set Topology

namespace Bost.Analytic

variable {L Q : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

theorem map_identityComponent_of_isOpenMap [LocallyConnectedSpace L]
    (q : L →* Q) (hq : Continuous q) (hqo : IsOpenMap q) :
    (identityComponent L).map q = identityComponent Q := by
  let U := (identityComponent L).map q
  have hU : IsOpen (U : Set Q) := hqo _ isOpen_connectedComponent
  let V : OpenSubgroup Q := ⟨U, hU⟩
  refine le_antisymm (fun _ ⟨x, hx, he⟩ => he ▸ mapsTo_identityComponent L q hq hx) ?_
  exact (show IsClopen (U : Set Q) from ⟨V.isClosed, hU⟩).connectedComponent_subset U.one_mem

def identityComponentCenter (L : Type*) [Group L] [TopologicalSpace L] [IsTopologicalGroup L] : Subgroup L :=
  (Subgroup.center (identityComponent L)).map (identityComponent L).subtype

instance identityComponentCenter_normal : (identityComponentCenter L).Normal :=
  ConjAct.normal_of_characteristic_of_normal

noncomputable section

variable (L)

def identityComponentCenterQuotientEquiv [LocallyConnectedSpace L] :
    (identityComponent L ⧸ Subgroup.center (identityComponent L)) ≃*
      identityComponent (L ⧸ identityComponentCenter L) := by
  let J := identityComponent L
  let q := QuotientGroup.mk' (identityComponentCenter L)
  let m := (q.comp J.subtype).codRestrict (identityComponent (L ⧸ identityComponentCenter L)) fun x =>
    mapsTo_identityComponent L q QuotientGroup.continuous_mk x.property
  have hm : Function.Surjective m := by
    intro x
    have h : x.val ∈ J.map q :=
      (map_identityComponent_of_isOpenMap q QuotientGroup.continuous_mk QuotientGroup.isOpenMap_coe).symm ▸ x.property
    obtain ⟨y, hy, he⟩ := h
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  have hker : Subgroup.center J = m.ker := by
    ext x
    constructor
    · intro hx
      apply MonoidHom.mem_ker.mpr
      apply Subtype.ext
      exact (QuotientGroup.eq_one_iff x.val).mpr ⟨x, hx, rfl⟩
    · intro hx
      have he : (x.val : L ⧸ identityComponentCenter L) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
      obtain ⟨y, hy, he⟩ := (QuotientGroup.eq_one_iff x.val).mp he
      exact (Subtype.ext he : y = x) ▸ hy
  exact (QuotientGroup.quotientMulEquivOfEq hker).trans (QuotientGroup.quotientKerEquivOfSurjective m hm)

theorem center_identityComponent_after_center_quotient_eq_bot [LocallyConnectedSpace L]
    [DiscreteTopology (Subgroup.center (identityComponent L))] :
    Subgroup.center (identityComponent (L ⧸ identityComponentCenter L)) = ⊥ := by
  let : ConnectedSpace (identityComponent L) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let e := identityComponentCenterQuotientEquiv L
  have h := Subgroup.map_center_eq e
  rw [center_quotient_center_eq_bot (identityComponent L), Subgroup.map_bot] at h
  exact h.symm

end

end Bost.Analytic
