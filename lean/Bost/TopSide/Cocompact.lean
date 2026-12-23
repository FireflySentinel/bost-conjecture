module

public import Bost.Statement.Cocompact
public import Bost.TopSide.CutoffExistence
public import Bost.TopSide.CutoffRestriction

@[expose] public section

noncomputable section
open scoped Pointwise ZeroAtInfty
open Set Topology MeasureTheory MeasureTheory.Measure

namespace Bost.Statement.CocompactSubspace

open Bost.TopSide

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

omit [TopologicalSpace G] in
theorem coe_smul_val (Y : CocompactSubspace G X) (g : G) (y : Y) : ((g • y : Y) : X) = g • (y : X) :=
  rfl

instance (Y : CocompactSubspace G X) [ProperSMul G X] : ProperSMul G Y where
  isProperMap_smul_pair := by
    let i : Y × Y → X × Y := fun p => ((p.1 : X), p.2)
    have hi : Continuous i := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hinj : Function.Injective i := by
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      simp only [i, Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) h.2
    refine isProperMap_of_comp_of_inj (g := i) ?_ hi ?_ hinj
    · exact (continuous_fst.smul continuous_snd).prodMk continuous_snd
    · exact ProperSMul.isProperMap_smul_pair_set (G := G) (t := (Y : Set X))

instance (Y : CocompactSubspace G X) [FirstCountableTopology X] : FirstCountableTopology Y :=
  TopologicalSpace.Subtype.firstCountableTopology (Y : Set X)

instance (Y : CocompactSubspace G X) [SecondCountableTopology X] : SecondCountableTopology Y :=
  TopologicalSpace.Subtype.secondCountableTopology (Y : Set X)

instance (Y : CocompactSubspace G X) [LocallyCompactSpace X] : LocallyCompactSpace Y :=
  Y.isClosed.locallyCompactSpace

instance : Max (CocompactSubspace G X) where
  max Y Z :=
    { carrier := (Y : Set X) ∪ Z
      smul_mem := fun g x hx => hx.elim (fun h => Or.inl (Y.smul_mem g h))
        (fun h => Or.inr (Z.smul_mem g h))
      isClosed := Y.isClosed.union Z.isClosed
      exists_isCompact := by
        obtain ⟨K, hK, hYK⟩ := Y.exists_isCompact
        obtain ⟨L, hL, hZL⟩ := Z.exists_isCompact
        refine ⟨K ∪ L, hK.union hL, union_subset (hYK.trans ?_) (hZL.trans ?_)⟩
        · exact smul_subset_smul_left subset_union_left
        · exact smul_subset_smul_left subset_union_right }

instance : SemilatticeSup (CocompactSubspace G X) where
  sup := max
  le_sup_left _ _ := fun _ h => Or.inl h
  le_sup_right _ _ := fun _ h => Or.inr h
  sup_le _ _ _ hY hZ := fun _ h => h.elim (fun h => hY h) (fun h => hZ h)

variable [IsTopologicalGroup G] [ProperSMul G X]

def ofIsCompact {K : Set X} (hK : IsCompact K) : CocompactSubspace G X where
  carrier := (univ : Set G) • K
  smul_mem g x hx := by
    obtain ⟨h, -, k, hk, rfl⟩ := hx
    exact ⟨g * h, mem_univ _, k, hk, mul_smul g h k⟩
  isClosed := isClosed_univ.smul_right_of_isCompact hK
  exists_isCompact := ⟨K, hK, subset_rfl⟩

omit [IsTopologicalGroup G] in
theorem subset_ofIsCompact {K : Set X} (hK : IsCompact K) : K ⊆ (ofIsCompact (G := G) hK : Set X) :=
  fun k hk => ⟨1, mem_univ _, k, hk, one_smul G k⟩

omit [IsTopologicalGroup G] in
theorem exists_le_of_isCompact {K : Set X} (hK : IsCompact K) :
    ∃ Y : CocompactSubspace G X, K ⊆ Y :=
  ⟨ofIsCompact hK, subset_ofIsCompact hK⟩

omit [TopologicalSpace G] in
omit [IsTopologicalGroup G] [ProperSMul G X] in
theorem exists_isCompact_cover (Y : CocompactSubspace G X) :
    ∃ K : Set Y, IsCompact K ∧ ∀ y : Y, ∃ g : G, g⁻¹ • y ∈ K := by
  obtain ⟨K, hK, hYK⟩ := Y.exists_isCompact
  refine ⟨Subtype.val ⁻¹' K, Y.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hK, ?_⟩
  intro y
  obtain ⟨g, -, k, hk, hgk⟩ := hYK y.property
  refine ⟨g, ?_⟩
  change ((g⁻¹ • y : Y) : X) ∈ K
  rw [coe_smul_val, ← hgk, inv_smul_smul]
  exact hk

omit [TopologicalSpace G] [IsTopologicalGroup G] [ProperSMul G X] in
theorem isClosedEmbedding_restrict {Y Z : CocompactSubspace G X} (h : Y ≤ Z) :
    IsClosedEmbedding (restrict h) := by
  have hc : IsClosedEmbedding ((Subtype.val : Z → X) ∘ restrict h) :=
    Y.isClosed.isClosedEmbedding_subtypeVal
  exact IsClosedEmbedding.of_comp_iff Z.isClosed.isClosedEmbedding_subtypeVal |>.mp hc

omit [TopologicalSpace G] [IsTopologicalGroup G] [ProperSMul G X] in
theorem restrict_smul {Y Z : CocompactSubspace G X} (h : Y ≤ Z) (g : G) (y : Y) :
    restrict h (g • y) = g • restrict h y := rfl

variable [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem exists_cutoff (μ : Measure G) [IsHaarMeasure μ] [T2Space X] [LocallyCompactSpace X]
    [FirstCountableTopology X] (Y : CocompactSubspace G X) : Nonempty (Cutoff μ Y) := by
  obtain ⟨K, hK, hcover⟩ := Y.exists_isCompact_cover
  exact exists_cutoff_of_isCompact μ hK hcover

end Bost.Statement.CocompactSubspace
