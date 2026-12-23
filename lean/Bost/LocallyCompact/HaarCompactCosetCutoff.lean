module

public import Bost.Analytic.CompactCosetProjection
public import Bost.LocallyCompact.HaarCutoffExistence

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Set

namespace Bost.LocallyCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem exists_haarCutoff_compactCosets (μ : Measure G) [IsHaarMeasure μ]
    (K : Subgroup G) (hK : IsCompact (K : Set G)) : Nonempty (HaarCutoff (X := G ⧸ K) μ) := by
  let : IsClosed (K : Set G) := hK.isClosed
  let : ProperSMul G (G ⧸ K) := Bost.Analytic.properSMul_compactCoset K hK
  let o : G ⧸ K := QuotientGroup.mk 1
  refine exists_haarCutoff μ (K := {o}) isCompact_singleton fun x => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨g, ?_⟩
  change (QuotientGroup.mk (g⁻¹ * g) : G ⧸ K) = QuotientGroup.mk 1
  rw [inv_mul_cancel]

end Bost.LocallyCompact
