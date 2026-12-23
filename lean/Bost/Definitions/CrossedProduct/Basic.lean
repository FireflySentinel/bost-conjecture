module

public import Mathlib

@[expose] public section

open scoped ENNReal NNReal

noncomputable section

namespace Bost

structure IsometricAction (𝕜 G A : Type*) [NormedField 𝕜] [Group G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] where
  toMonoidHom : G →* (A ≃+* A)
  norm_toMonoidHom (g : G) (a : A) : ‖toMonoidHom g a‖ = ‖a‖
  smul_toMonoidHom (g : G) (c : 𝕜) (a : A) : toMonoidHom g (c • a) = c • toMonoidHom g a

namespace IsometricAction

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

instance : CoeFun (IsometricAction 𝕜 G A) (fun _ => G → A ≃+* A) :=
  ⟨fun α g => α.toMonoidHom g⟩

end IsometricAction

end Bost
