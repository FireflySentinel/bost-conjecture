module

public import Definitions.CrossedProduct.Basic

@[expose] public section

noncomputable section

namespace Bost

namespace IsometricAction

variable {𝕜 G H A : Type*} [NormedField 𝕜] [Group G] [Group H]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

def restrict (α : IsometricAction 𝕜 G A) (f : H →* G) : IsometricAction 𝕜 H A where
  toMonoidHom := α.toMonoidHom.comp f
  norm_toMonoidHom g := α.norm_toMonoidHom (f g)
  smul_toMonoidHom g := α.smul_toMonoidHom (f g)

end IsometricAction

end Bost
