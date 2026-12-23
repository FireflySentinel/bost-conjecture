module

public import Bost.KK.Descent.Factorization

@[expose] public section

noncomputable section
open CategoryTheory

namespace Bost.KK

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

section Functor

variable {M : Obj.{u} 𝕜 G → Type*} [∀ X, AddCommGroup (M X)]
  (push : ∀ {X Y : Obj.{u} 𝕜 G}, EquivHom X Y → (M X →+ M Y))
  (F : ∀ {X Y : Obj.{u} 𝕜 G}, (X ⟶ Y) → (M X →+ M Y))

theorem map_comp_of_factorization
    (hid : ∀ X : Obj.{u} 𝕜 G, push (EquivHom.id X) = AddMonoidHom.id (M X))
    (hhom : ∀ {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y), F (ofHom f) = push f)
    (hleft : ∀ {X Y Z : Obj.{u} 𝕜 G} (f : EquivHom X Y) (w : Y ⟶ Z),
      F (ofHom f ≫ w) = (F w).comp (push f))
    (hright : ∀ {X Y Z : Obj.{u} 𝕜 G} (w : X ⟶ Y) (f : EquivHom Y Z),
      F (w ≫ ofHom f) = (push f).comp (F w))
    {X Y Z : Obj.{u} 𝕜 G} (a : X ⟶ Y) (b : Y ⟶ Z) (s : SkandalisFactorization a) :
    F (a ≫ b) = (F b).comp (F a) := by
  have hunit : ∀ W : Obj.{u} 𝕜 G, F (𝟙 W) = AddMonoidHom.id (M W) := fun W => by
    rw [← ofHom_id, hhom, hid]
  have hr : (push s.θ).comp (F s.inv) = AddMonoidHom.id (M X) := by
    rw [← hright, s.inv_hom, hunit]
  have h1 : (F (a ≫ b)).comp (push s.θ) = (F b).comp (push s.η) := by
    rw [← hleft, ← Category.assoc, s.fac, hleft]
  have h2 : (F a).comp (push s.θ) = push s.η := by
    rw [← hleft, s.fac, hhom]
  calc F (a ≫ b) = ((F (a ≫ b)).comp (push s.θ)).comp (F s.inv) := by
        rw [AddMonoidHom.comp_assoc, hr, AddMonoidHom.comp_id]
    _ = (F b).comp (((F a).comp (push s.θ)).comp (F s.inv)) := by
        rw [h1, h2, AddMonoidHom.comp_assoc]
    _ = (F b).comp (F a) := by
        rw [AddMonoidHom.comp_assoc, hr, AddMonoidHom.comp_id]

theorem map_comp_of_functorial
    (hid : ∀ X : Obj.{u} 𝕜 G, push (EquivHom.id X) = AddMonoidHom.id (M X))
    (hhom : ∀ {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y), F (ofHom f) = push f)
    (hleft : ∀ {X Y Z : Obj.{u} 𝕜 G} (f : EquivHom X Y) (w : Y ⟶ Z),
      F (ofHom f ≫ w) = (F w).comp (push f))
    (hright : ∀ {X Y Z : Obj.{u} 𝕜 G} (w : X ⟶ Y) (f : EquivHom Y Z),
      F (w ≫ ofHom f) = (push f).comp (F w))
    {X Y Z : Obj.{u} 𝕜 G} (a : X ⟶ Y) (b : Y ⟶ Z) :
    F (a ≫ b) = (F b).comp (F a) :=
  map_comp_of_factorization push F hid hhom hleft hright a b
    (nonempty_skandalisFactorization a).some

end Functor

end Bost.KK
