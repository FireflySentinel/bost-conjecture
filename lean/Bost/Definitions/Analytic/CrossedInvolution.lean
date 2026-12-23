module

public import Definitions.CrossedProduct.Basic

@[expose] public section

noncomputable section

namespace Bost

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]

class IsometricAction.PreservesStar (α : IsometricAction 𝕜 G A) : Prop where
  map_star (g : G) (a : A) : α g (star a) = star (α g a)

end Bost
