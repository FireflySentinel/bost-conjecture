module

public import Definitions.LocallyCompact.HaarCrossedProduct
public import Definitions.CrossedProduct.Subgroup
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Topology

namespace Bost.Statement

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

instance subgroupIsTopologicalGroup (H : OpenSubgroup G) : IsTopologicalGroup H :=
  (inferInstance : IsTopologicalGroup H.toSubgroup)

instance subgroupSecondCountableTopology (H : OpenSubgroup G) : SecondCountableTopology H :=
  (IsEmbedding.subtypeVal : IsEmbedding ((↑) : H → G)).secondCountableTopology

def subgroupMeasure (μ : Measure G) (H : OpenSubgroup G) : Measure H :=
  μ.comap (Subtype.val : H → G)

instance subgroupMeasure_sigmaFinite (μ : Measure G) [SigmaFinite μ] (H : OpenSubgroup G) :
    SigmaFinite (subgroupMeasure μ H) := by
  have emb : MeasurableEmbedding (Subtype.val : H → G) := MeasurableEmbedding.subtype_coe H.isOpen.measurableSet
  let : SigmaFinite ((subgroupMeasure μ H).map (Subtype.val : H → G)) := by
    rw [subgroupMeasure, emb.map_comap, Subtype.range_coe]
    infer_instance
  exact SigmaFinite.of_map _ emb.measurable.aemeasurable inferInstance

instance subgroupMeasure_isMulLeftInvariant (μ : Measure G) [IsMulLeftInvariant μ]
    (H : OpenSubgroup G) : IsMulLeftInvariant (subgroupMeasure μ H) where
  map_mul_left_eq_self g := by
    have emb : MeasurableEmbedding (Subtype.val : H → G) := MeasurableEmbedding.subtype_coe H.isOpen.measurableSet
    have he : (subgroupMeasure μ H).map (Subtype.val : H → G) = μ.restrict (H : Set G) := by
      rw [subgroupMeasure, emb.map_comap, Subtype.range_coe]
    apply emb.map_injective
    have hm : (fun x : G => (g : G) * x) ⁻¹' (H : Set G) = (H : Set G) := by
      ext x
      change (g : G) * x ∈ (H : Set G) ↔ x ∈ (H : Set G)
      exact ⟨fun h => (H.mul_mem_cancel_left g.property).mp h, H.mul_mem g.property⟩
    have hg : Measurable (fun x : H => g * x) :=
      ((measurable_const_mul (g : G)).comp emb.measurable).subtype_mk
    rw [Measure.map_map emb.measurable hg,
      show (Subtype.val : H → G) ∘ (fun x : H => g * x) =
        (fun x : G => (g : G) * x) ∘ (Subtype.val : H → G) from rfl,
      ← Measure.map_map (measurable_const_mul (g : G)) emb.measurable,
      he]
    have h := (measurePreserving_mul_left μ (g : G)).restrict_preimage H.isOpen.measurableSet
    rw [hm] at h
    exact h.map_eq

variable {𝕜 A : Type*} [NormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

abbrev subgroupAction (α : IsometricAction 𝕜 G A) (H : OpenSubgroup G) : IsometricAction 𝕜 H A :=
  α.restrict H.toSubgroup.subtype

instance subgroupAction_stronglyContinuous (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (H : OpenSubgroup G) : (subgroupAction α H).StronglyContinuous where
  continuous_orbit a :=
    (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a).comp continuous_subtype_val

end Bost.Statement
