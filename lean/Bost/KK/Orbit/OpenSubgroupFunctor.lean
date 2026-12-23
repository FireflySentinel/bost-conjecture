module

public import Bost.KK.Orbit.Adjunction

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open CategoryTheory

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact

universe u v
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] Obj.res Obj.pullback StarObj

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) {X Y Z : Obj.{u} 𝕜 U}

def indKKMap (x : X ⟶ Y) : indObj U X ⟶ indObj U Y :=
  induction U X (indObj U Y) (x ≫ ofHom (baseInclude U Y))

theorem restriction_indKKMap (x : X ⟶ Y) :
    restriction U X (indObj U Y) (indKKMap U x) = x ≫ ofHom (baseInclude U Y) :=
  restriction_induction U X (indObj U Y) _

theorem indKKMap_id (X : Obj.{u} 𝕜 U) : indKKMap U (𝟙 X) = 𝟙 (indObj U X) := by
  apply (adjunction U X (indObj U X)).injective
  change restriction U X (indObj U X) (indKKMap U (𝟙 X)) =
    restriction U X (indObj U X) (𝟙 (indObj U X))
  rw [restriction_indKKMap,Category.id_comp,restriction]
  have hm := (res U.toSubgroup).map_id (indObj U X)
  erw [hm,Category.comp_id]

theorem indKKMap_comp (x : X ⟶ Y) (y : Y ⟶ Z) :
    indKKMap U (x ≫ y) = indKKMap U x ≫ indKKMap U y := by
  apply (adjunction U X (indObj U Z)).injective
  change restriction U X (indObj U Z) (indKKMap U (x≫y)) =
    restriction U X (indObj U Z) (indKKMap U x≫indKKMap U y)
  rw [restriction_indKKMap,restriction,Functor.map_comp,← Category.assoc]
  have hx := restriction_indKKMap U x
  change ofHom (baseInclude U X) ≫ (res U.toSubgroup).map (indKKMap U x) =
    x ≫ ofHom (baseInclude U Y) at hx
  rw [hx]
  symm
  calc
    _ = x ≫ (ofHom (baseInclude U Y) ≫ (res U.toSubgroup).map (indKKMap U y)) := Category.assoc _ _ _
    _ = x ≫ (y ≫ ofHom (baseInclude U Z)) := congrArg (x ≫ ·) (restriction_indKKMap U y)
    _ = _ := (Category.assoc _ _ _).symm

theorem indKKMap_add (x y : X ⟶ Y) : indKKMap U (x+y) = indKKMap U x + indKKMap U y := by
  apply (adjunction U X (indObj U Y)).injective
  change restriction U X (indObj U Y) (indKKMap U (x+y)) =
    (adjunction U X (indObj U Y)) (indKKMap U x + indKKMap U y)
  rw [restriction_indKKMap,map_add]
  change (x+y) ≫ ofHom (baseInclude U Y) =
    restriction U X (indObj U Y) (indKKMap U x) + restriction U X (indObj U Y) (indKKMap U y)
  rw [restriction_indKKMap,restriction_indKKMap,Preadditive.add_comp]

omit [LocallyCompactSpace G] [T2Space G] in
theorem baseInclude_natural (f : EquivHom X Y) :
    (baseInclude U X).comp ((indHom U f).pullback U.toSubgroup.subtype continuous_subtype_val) =
      f.comp (baseInclude U Y) := by
  apply EquivHom.ext
  intro a
  apply ZeroAtInftyContinuousMap.ext
  intro i
  change f.toHom ((baseInclude U X).toHom a i) =
    (baseInclude U Y).toHom (f.toHom a) i
  change f.toHom (if i=origin U then a else 0) = if i=origin U then f.toHom a else 0
  split_ifs <;> simp

theorem indKKMap_ofHom (f : EquivHom X Y) : indKKMap U (ofHom f) = ofHom (indHom U f) := by
  apply (adjunction U X (indObj U Y)).injective
  change restriction U X (indObj U Y) (indKKMap U (ofHom f)) =
    restriction U X (indObj U Y) (ofHom (indHom U f))
  rw [restriction_indKKMap,restriction]
  change ofHom f ≫ ofHom (baseInclude U Y) =
    ofHom (baseInclude U X) ≫ (pullback U.toSubgroup.subtype continuous_subtype_val).map (ofHom (indHom U f))
  rw [pullback_map_ofHom,← ofHom_comp,← ofHom_comp,baseInclude_natural]

def indFunctor : Obj.{u} 𝕜 U ⥤ Obj.{u} 𝕜 G where
  obj := indObj U
  map := indKKMap U
  map_id := indKKMap_id U
  map_comp := indKKMap_comp U

instance indFunctor_additive : (indFunctor U (𝕜 := 𝕜)).Additive where
  map_add {X Y} f g := indKKMap_add U (X := X) (Y := Y) f g

def indUnit : 𝟭 (Obj.{u} 𝕜 U) ⟶ indFunctor U ⋙ res U.toSubgroup where
  app X := ofHom (baseInclude U X)
  naturality _ _ f := (restriction_indKKMap U f).symm

end Bost.KK.Orbit
