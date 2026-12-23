module

public import Bost.KK.Orbit.CompactInductionStagesObj

@[expose] public noncomputable section

open Set Topology CategoryTheory

namespace Bost.KK.Orbit

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] (U : OpenSubgroup G) (K : Subgroup U)

abbrev outerSubgroup := K.map U.toSubgroup.subtype

def outerSubgroupEquiv : K ≃* outerSubgroup U K :=
  K.equivMapOfInjective U.toSubgroup.subtype U.toSubgroup.subtype_injective

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [IsTopologicalGroup G] in
theorem continuous_outerSubgroupEquiv : Continuous (outerSubgroupEquiv U K) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [IsTopologicalGroup G] in
theorem continuous_outerSubgroupEquiv_symm : Continuous (outerSubgroupEquiv U K).symm := by
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  have h : (fun x : outerSubgroup U K => ((outerSubgroupEquiv U K).symm x).val.val) =
    fun x => x.val := by
    funext x
    exact congrArg Subtype.val ((outerSubgroupEquiv U K).apply_symm_apply x)
  change Continuous (fun x : outerSubgroup U K => ((outerSubgroupEquiv U K).symm x).val.val)
  rw [h]
  exact continuous_subtype_val

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [IsTopologicalGroup G] in
theorem outerSubgroup_compact (hK : IsCompact (K : Set U)) :
    IsCompact (outerSubgroup U K : Set G) :=
  hK.image continuous_subtype_val

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [IsTopologicalGroup G] in
theorem outerSubgroup_le : outerSubgroup U K ≤ U.toSubgroup := by
  rintro x ⟨k,_,rfl⟩
  exact k.property

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [IsTopologicalGroup G] in
theorem inner_outerSubgroup_eq : innerSubgroup U (outerSubgroup U K) = K :=
  K.comap_map_eq_self_of_injective U.toSubgroup.subtype_injective

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem continuous_subgroupCongr {K L : Subgroup U} (h : K = L) :
    Continuous (MulEquiv.subgroupCongr h) := by
  subst L
  exact continuous_id

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [IsTopologicalGroup G] in
theorem outerInnerSubgroupHom :
    ((outerSubgroupEquiv U K).symm.toMonoidHom.comp (innerSubgroupMap U (outerSubgroup U K))) =
      (MulEquiv.subgroupCongr (inner_outerSubgroup_eq U K)).toMonoidHom := by
  apply MonoidHom.ext
  intro k
  apply Subtype.ext
  apply Subtype.ext
  have h := congrArg Subtype.val ((outerSubgroupEquiv U K).apply_symm_apply
    (innerSubgroupMap U (outerSubgroup U K) k))
  change ((outerSubgroupEquiv U K).symm (innerSubgroupMap U (outerSubgroup U K) k)).val.val = k.val.val at h
  exact h

variable (B : Obj.{max u v} ℂ K)

abbrev outerObj : Obj.{max u v} ℂ (outerSubgroup U K) :=
  B.pullback (outerSubgroupEquiv U K).symm.toMonoidHom (continuous_outerSubgroupEquiv_symm U K)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem inner_outerObj_eq :
    innerObj U (outerSubgroup U K) (outerObj U K B) =
      B.pullback (MulEquiv.subgroupCongr (inner_outerSubgroup_eq U K)).toMonoidHom
        (continuous_subgroupCongr U (inner_outerSubgroup_eq U K)) := by
  rw [show innerObj U (outerSubgroup U K) (outerObj U K B) =
    (B.pullback (outerSubgroupEquiv U K).symm.toMonoidHom (continuous_outerSubgroupEquiv_symm U K)).pullback
      (innerSubgroupMap U (outerSubgroup U K)) (continuous_innerSubgroupMap U (outerSubgroup U K)) from rfl]
  erw [Obj.pullback_pullback]
  congr 1
  exact outerInnerSubgroupHom U K

local instance compactSubgroupTransitivityLocallyCompact : LocallyCompactSpace U.toSubgroup :=
  U.isOpen.locallyCompactSpace

theorem ind_subgroupCongr {K L : Subgroup U} [IsClosed (K : Set U)] [IsClosed (L : Set U)]
    (h : L = K) (B : Obj.{max u v} ℂ K) :
    (B.pullback (MulEquiv.subgroupCongr h).toMonoidHom (continuous_subgroupCongr U h)).ind L =
      B.ind K := by
  subst L
  rfl

def compactSubgroupInductionIso (hK : IsCompact (K : Set U)) :
    let : IsClosed (K : Set U) := hK.isClosed
    let : IsClosed (outerSubgroup U K : Set G) := (outerSubgroup_compact U K hK).isClosed
    indObj U (B.ind K) ≅ (outerObj U K B).ind (outerSubgroup U K) := by
  let : IsClosed (K : Set U) := hK.isClosed
  let : IsClosed (outerSubgroup U K : Set G) := (outerSubgroup_compact U K hK).isClosed
  let : IsClosed (innerSubgroup U (outerSubgroup U K) : Set U) :=
    (innerSubgroup_compact U (outerSubgroup U K) (outerSubgroup_compact U K hK)).isClosed
  let e := compactInductionStagesIso U (outerSubgroup U K) (outerSubgroup_le U K)
    (outerSubgroup_compact U K hK) (outerObj U K B)
  have he : (innerObj U (outerSubgroup U K) (outerObj U K B)).ind (innerSubgroup U (outerSubgroup U K)) =
      B.ind K := by
    erw [inner_outerObj_eq,ind_subgroupCongr]
  exact eqToIso (congrArg (indObj U) he.symm) ≪≫ e.symm

end Bost.KK.Orbit
