module

public import Mathlib.Topology.Instances.Shrink
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public noncomputable section

open TopologicalSpace Set Filter MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Universal

theorem small_secondCountable (X : Type*) [TopologicalSpace X] [T0Space X]
    [SecondCountableTopology X] : Small.{0} X := by
  obtain ⟨b,hb⟩ := exists_seq_basis X
  refine small_of_injective (f:= fun x : X => fun n : ℕ => x ∈ b n) ?_
  intro x y h
  apply nhds_injective
  ext s
  rw [hb.mem_nhds_iff,hb.mem_nhds_iff]
  constructor
  · rintro ⟨_,⟨n,rfl⟩,hx,hsub⟩
    exact ⟨b n,⟨n,rfl⟩,Eq.mp (congrFun h n) hx,hsub⟩
  · rintro ⟨_,⟨n,rfl⟩,hy,hsub⟩
    exact ⟨b n,⟨n,rfl⟩,Eq.mpr (congrFun h n) hy,hsub⟩

section Shrink
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

local instance smallGroupInstance : Small.{0} G := small_secondCountable G

instance smallGroupTopological : IsTopologicalGroup (Shrink.{0} G) :=
  (Shrink.homeomorph G).symm.isInducing.isTopologicalGroup (Shrink.mulEquiv (α:=G))

instance smallGroupT2 : T2Space (Shrink.{0} G) := (Shrink.homeomorph G).t2Space

instance smallGroupSecondCountable : SecondCountableTopology (Shrink.{0} G) :=
  (Shrink.homeomorph G).symm.isEmbedding.secondCountableTopology

instance smallGroupLocallyCompact : LocallyCompactSpace (Shrink.{0} G) :=
  (Shrink.homeomorph G).symm.isOpenEmbedding.locallyCompactSpace

instance smallGroupMeasurable : MeasurableSpace (Shrink.{0} G) := borel _

instance smallGroupBorel : BorelSpace (Shrink.{0} G) := ⟨rfl⟩

def smallGroupCompact : PositiveCompacts (Shrink.{0} G) := Classical.choice PositiveCompacts.nonempty'

def smallGroupHaar : Measure (Shrink.{0} G) := haarMeasure (smallGroupCompact G)

instance smallGroupHaarIsHaar : IsHaarMeasure (smallGroupHaar G) := inferInstanceAs (IsHaarMeasure (haarMeasure _))

instance smallGroupHaarSFinite : SFinite (smallGroupHaar G) := inferInstanceAs (SFinite (haarMeasure _))

instance smallGroupHaarRegular : (smallGroupHaar G).Regular := inferInstanceAs ((haarMeasure _).Regular)

end Shrink

end Bost.Criterion.Universal
