module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

noncomputable section
open Set Topology Filter OnePoint TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.TopSide

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X]

theorem isTopologicalBasis_onePoint :
    IsTopologicalBasis ((fun U : Set X => ((↑) '' U : Set (OnePoint X))) '' countableBasis X ∪
      range fun n : ℕ => ((↑) '' (CompactExhaustion.choice X n)ᶜ ∪ {∞} : Set (OnePoint X))) := by
  let K := CompactExhaustion.choice X
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro u (⟨U, hU, rfl⟩ | ⟨n, rfl⟩)
    · exact isOpen_image_coe.mpr (isOpen_of_mem_countableBasis hU)
    · have hmem : (∞ : OnePoint X) ∈ ((↑) '' (K n)ᶜ ∪ {∞} : Set (OnePoint X)) := Or.inr rfl
      rw [isOpen_iff_of_mem hmem]
      have hpre : ((↑) ⁻¹' ((↑) '' (K n)ᶜ ∪ {∞} : Set (OnePoint X)) : Set X) = (K n)ᶜ := by
        ext x
        simp
      rw [hpre, compl_compl]
      exact ⟨(K.isCompact n).isClosed, K.isCompact n⟩
  · intro a u ha hu
    induction a using OnePoint.rec with
    | infty =>
      obtain ⟨s, ⟨hsc, hsk⟩, hsu⟩ := hasBasis_nhds_infty.mem_iff.mp (hu.mem_nhds ha)
      obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hsk
      refine ⟨_, Or.inr ⟨n, rfl⟩, Or.inr rfl, ?_⟩
      refine Subset.trans ?_ hsu
      exact union_subset_union_left _ (image_mono (compl_subset_compl.mpr hn))
    | coe x =>
      have hopen : IsOpen ((↑) ⁻¹' u : Set X) := (isOpen_def.mp hu).2
      obtain ⟨V, hV, hxV, hVu⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
        (show x ∈ ((↑) ⁻¹' u : Set X) from ha) hopen
      exact ⟨_, Or.inl ⟨V, hV, rfl⟩, mem_image_of_mem _ hxV, image_subset_iff.mpr hVu⟩

instance secondCountableTopology_onePoint : SecondCountableTopology (OnePoint X) :=
  isTopologicalBasis_onePoint.secondCountableTopology
    (((countable_countableBasis X).image _).union (countable_range _))

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem norm_toOnePoint (f : C₀(X, ℝ)) : ‖f.toOnePoint‖ = ‖f‖ := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun p => ?_
    induction p using OnePoint.rec with
    | infty => simp
    | coe x => exact f.toBCF.norm_coe_le_norm x
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
    exact f.toOnePoint.norm_coe_le_norm (x : OnePoint X)

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem isometry_toOnePoint : Isometry (fun f : C₀(X, ℝ) => f.toOnePoint) := by
  refine AddMonoidHomClass.isometry_of_norm
    (ZeroAtInftyContinuousMap.toOnePointAddMonoidHom X ℝ) fun f => ?_
  exact norm_toOnePoint f

instance secondCountableTopology_zeroAtInfty : SecondCountableTopology C₀(X, ℝ) :=
  isometry_toOnePoint.isEmbedding.secondCountableTopology

end Bost.TopSide
