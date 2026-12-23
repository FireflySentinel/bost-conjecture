module

public import Bost.Graph.Bott.Props

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure WithLp

namespace Bost.Graph.Bott

universe u w

theorem entryWitness : EntryWitness.{u, w} := by
  intro G _ _ _ _ _ _ _ _ μ _ A _ α _ Y _ _ _ y y' r b hb hne
  rcases hb.1 with h0 | hd
  · by_contra hcon
    apply hne
    have hsnd : (ofLp b).snd = 0 := by
      apply LocallyCompact.HaarCrossedProduct.ext
      filter_upwards [hb.2, LocallyCompact.HaarCrossedProduct.coe_zero (α := α) (μ := μ)]
        with g hg hz
      rw [hg (fun h => hcon ⟨g, h⟩), hz]
      rfl
    have hb0 : ofLp b = 0 := Unitization.ext h0 hsnd
    rw [← toLp_ofLp 1 b, hb0, toLp_zero]
  · exact ⟨1, by rwa [one_smul]⟩

end Bost.Graph.Bott
