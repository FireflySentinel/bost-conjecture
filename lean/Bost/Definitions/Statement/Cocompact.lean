module

public import Definitions.LocallyCompact.C0Action
public import Definitions.Statement.Algebra

@[expose] public section

noncomputable section

open scoped Pointwise ZeroAtInfty

open Set Topology MeasureTheory MeasureTheory.Measure

namespace Bost.Statement

universe u v

structure CocompactSubspace (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] where
  carrier : Set X
  smul_mem : ∀ (g : G) {x : X}, x ∈ carrier → g • x ∈ carrier
  isClosed : IsClosed carrier
  exists_isCompact : ∃ K : Set X, IsCompact K ∧ carrier ⊆ (univ : Set G) • K

namespace CocompactSubspace

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

instance : SetLike (CocompactSubspace G X) X :=
  ⟨CocompactSubspace.carrier, fun p q h => by cases p; cases q; congr⟩

instance : PartialOrder (CocompactSubspace G X) := .ofSetLike (CocompactSubspace G X)

instance : SMulMemClass (CocompactSubspace G X) G X where
  smul_mem {Y} g _ hx := Y.smul_mem g hx

instance (Y : CocompactSubspace G X) [ContinuousConstSMul G X] : ContinuousConstSMul G Y where
  continuous_const_smul g :=
    ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _

instance (Y : CocompactSubspace G X) [TopologicalSpace G] [ContinuousSMul G X] :
    ContinuousSMul G Y where
  continuous_smul := (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

def restrict {Y Y' : CocompactSubspace G X} (h : Y ≤ Y') : CocompactMap Y Y' where
  toFun y := ⟨y.1, h y.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _
  cocompact_tendsto' := by
    have he : IsClosedEmbedding (fun y : Y => (⟨y.1, h y.2⟩ : Y')) := by
      refine ⟨⟨?_, fun a b hab => Subtype.ext (congrArg (Subtype.val : Y' → X) hab)⟩, ?_⟩
      · exact (IsInducing.subtypeVal.of_comp_iff (g := Subtype.val)).mp IsInducing.subtypeVal
      · have hc : IsClosed ((Subtype.val : Y' → X) ⁻¹' (Y : Set X)) :=
          Y.isClosed.preimage continuous_subtype_val
        convert hc using 1
        ext y
        exact ⟨fun hz => Exists.elim hz fun z hz => hz ▸ z.2, fun hy => ⟨⟨y.1, hy⟩, rfl⟩⟩
    exact he.tendsto_cocompact

end CocompactSubspace

end Bost.Statement
