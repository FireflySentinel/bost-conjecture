module

public import Bost.Corollaries.Comparison

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace Bost.Corollaries

open Statement

universe u v w

theorem comparison_of_bost {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NeZero (BottData.c 𝕜)] (h : BostTheorem.{u,v} 𝕜) : ComparisonTheorem.{u, v} 𝕜 := by
  intro G _ _ _ _ _ _ _ _ μ _ X _ _ _ _ _ _ _ hX A _ _ hA j
  have hb := (h G).2 μ X hX A inferInstance hA j
  exact assemblyComparisonResult_of_bost.{u, v, _} (X := X) (A := A) (μ := μ) (j := j)
    (toReduced μ A).toNonUnitalAlgHom (continuous_toReduced μ A) hb

end Bost.Corollaries
