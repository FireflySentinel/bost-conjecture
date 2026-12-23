module

public import Bost.KK.Category

@[expose] public section

noncomputable section
open CategoryTheory

namespace Bost.KK

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

structure SkandalisFactorization {X Y : Obj.{u} 𝕜 G} (a : X ⟶ Y) where
  src : Obj.{u} 𝕜 G
  θ : EquivHom src X
  η : EquivHom src Y
  inv : X ⟶ src
  hom_inv : ofHom θ ≫ inv = 𝟙 src
  inv_hom : inv ≫ ofHom θ = 𝟙 X
  fac : ofHom θ ≫ a = ofHom η

end Bost.KK
