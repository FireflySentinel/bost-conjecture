module

public import Definitions.Statement.Subgroup

public import Bost.LocallyCompact.HaarCrossedProduct
public import Bost.CrossedProduct.Subgroup
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Topology

namespace Bost.Statement

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem subgroupMeasurableEmbedding (H : OpenSubgroup G) :
    MeasurableEmbedding (Subtype.val : H → G) :=
  MeasurableEmbedding.subtype_coe H.isOpen.measurableSet

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem map_subgroupMeasure (μ : Measure G) (H : OpenSubgroup G) :
    (subgroupMeasure μ H).map (Subtype.val : H → G) = μ.restrict (H : Set G) := by
  rw [subgroupMeasure, (subgroupMeasurableEmbedding H).map_comap, Subtype.range_coe]

variable {𝕜 A : Type*} [NormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

end Bost.Statement
