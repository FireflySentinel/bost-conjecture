module

public import Bost.LieQuotient.ProperSlice.Saturation

@[expose] public noncomputable section

open Set Filter Topology
open scoped Pointwise

namespace Bost.LieQuotient

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

def subgroupCosetInclusion (H : OpenSubgroup G) (K : Subgroup H) :
    H ⧸ K → G ⧸ K.map H.toSubgroup.subtype :=
  Quotient.map' Subtype.val fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact ⟨a⁻¹*b,h,rfl⟩

omit [IsTopologicalGroup G] in
theorem subgroupCosetInclusion_continuous (H : OpenSubgroup G) (K : Subgroup H) :
    Continuous (subgroupCosetInclusion H K) :=
  (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr (QuotientGroup.continuous_mk.comp continuous_subtype_val)

omit [IsTopologicalGroup G] in
theorem subgroupCosetInclusion_smul (H : OpenSubgroup G) (K : Subgroup H) (h : H) (a : H ⧸ K) :
    subgroupCosetInclusion H K (h • a) = (h:G) • subgroupCosetInclusion H K a := by
  induction a using Quotient.inductionOn' with
  | h a => rfl

variable [ProperSMul G X]

theorem ProperSliceAt.nonempty_extendOpen {x : X} (H : OpenSubgroup G)
    (hH : MulAction.stabilizer G x ≤ H.toSubgroup) (s : ProperSliceAt (G:=H) x) :
    Nonempty (ProperSliceAt (G:=G) x) := by
  obtain ⟨W₀,hW₀,hx₀,htransport⟩ := exists_open_transporter_subset H hH
  let W := W₀ ∩ s.neighborhood
  have hW : IsOpen W := hW₀.inter s.open_neighborhood
  have hx : x ∈ W := ⟨hx₀,s.mem_neighborhood⟩
  let K := s.subgroup.map H.toSubgroup.subtype
  have hK : IsCompact (K : Set G) := s.compact.image continuous_subtype_val
  let j := subgroupCosetInclusion H s.subgroup
  let F (y : W) : G ⧸ K := j (s.map ⟨y,y.property.2⟩)
  have hF : Continuous F := (subgroupCosetInclusion_continuous H s.subgroup).comp
    (s.continuous_map.comp (continuous_subtype_val.subtype_mk _))
  apply ProperSliceAt.nonempty_of_local K hK W hW hx F hF
  intro g y hgy
  have hmem := htransport g y y.property.1 hgy.1
  let h : H := ⟨g,hmem⟩
  have he := s.equivariant h y y.property.2
  have hs : s.map ⟨g • (y:X),hgy.2⟩ = h • s.map ⟨y,y.property.2⟩ := he
  change j (s.map ⟨g • (y:X),hgy.2⟩)=g • j (s.map ⟨y,y.property.2⟩)
  rw [hs]
  exact subgroupCosetInclusion_smul H s.subgroup h _

end Bost.LieQuotient
