module

public import Bost.Analytic.ProperCutoff
public import Bost.Analytic.IdempotentKZero

@[expose] public section

noncomputable section
open scoped ZeroAtInfty

namespace Bost.Analytic.ProperPatch

variable {G : Type*} [Group G]
variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

def cutoffKZero (Y : ProperPatch G) : NonUnitalK 𝕜
    (I := CrossedProduct (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y.Points) (A := 𝕜))) 0 :=
  idealIdempotentKZero (Y.compactCutoff.projection 𝕜) Y.compactCutoff.projection_idempotent

theorem continuous_restrictCrossed {Y Z : ProperPatch G} (h : Y.space ⊆ Z.space) :
    Continuous (restrictCrossed h 𝕜) :=
  CrossedProduct.continuous_coefficientLinearMap (restrict h 𝕜) (norm_restrict_le h 𝕜)

theorem map_cutoffKZero {Y Z : ProperPatch G} (h : Y.space ⊆ Z.space) :
    nonUnitalKComparisonMap (restrictCrossed h 𝕜) (continuous_restrictCrossed 𝕜 h) 0
      (cutoffKZero 𝕜 Z) = cutoffKZero 𝕜 Y := by
  exact map_idealIdempotentKZero_eq (restrictCrossed h 𝕜) (continuous_restrictCrossed 𝕜 h)
    (Z.compactCutoff.projection 𝕜) Z.compactCutoff.projection_idempotent
    (Y.compactCutoff.projection 𝕜) Y.compactCutoff.projection_idempotent
    (restrictCrossed_cutoffProjection h 𝕜)

end Bost.Analytic.ProperPatch
