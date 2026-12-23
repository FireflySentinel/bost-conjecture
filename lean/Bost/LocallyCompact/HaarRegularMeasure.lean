module

public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

open MeasureTheory MeasureTheory.Measure TopologicalSpace

namespace Bost.LocallyCompact

theorem haarRegularOfSecondCountable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] : μ.Regular := by
  obtain ⟨K⟩ := (inferInstance : Nonempty (PositiveCompacts G))
  exact regular_of_isMulLeftInvariant K.isCompact K.interior_nonempty
    (K.isCompact.measure_lt_top (μ := μ)).ne

end Bost.LocallyCompact
