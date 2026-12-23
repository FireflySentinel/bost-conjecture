module

public import Bost.Criterion.Universal

@[expose] public noncomputable section
open CategoryTheory

namespace Bost.Criterion

open KK

universe u v w z

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {D : Type z} [Category.{w} D]

def restrictionExtension (U : Obj.{u} 𝕜 G ⥤ D) : MeyerExtension (toKK ⋙ U) where
  map x := U.map x
  map_id X := U.map_id (toKK.obj X)
  map_comp x y := U.map_comp x y
  map_ofHom _ := rfl

theorem naturality {U V : Obj.{u} 𝕜 G ⥤ D}
    (t : ∀ A, U.obj A ⟶ V.obj A)
    (h : ∀ {A B} (f : EquivHom A B), U.map (ofHom f) ≫ t B = t A ≫ V.map (ofHom f))
    {A B : Obj.{u} 𝕜 G} (x : A ⟶ B) :
    U.map x ≫ t B = t A ≫ V.map x := by
  let τ : toKK ⋙ U ⟶ toKK ⋙ V :=
    { app := fun X => t (toKK.obj X)
      naturality := fun X Y f => h (A := X) (B := Y) f }
  exact ((restrictionExtension U).naturality (restrictionExtension V) τ
    (X := A) (Y := B) x).symm

end Bost.Criterion
