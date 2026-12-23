module

public import Definitions.CrossedProduct.Basic

@[expose] public section

noncomputable section

namespace Bost.IsometricAction

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

class StronglyContinuous (α : IsometricAction 𝕜 G A) : Prop where
  continuous_orbit (a : A) : Continuous fun g : G => α g a

end Bost.IsometricAction
