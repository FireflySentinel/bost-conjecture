module

public import Bost.KK.Category
public import Bost.Statement.Assembly
public import Bost.KK.SuspensionProduct
public import Bost.KK.SuspensionSum
public import Bost.KK.Descent.SourceClass
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.KK

open Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

namespace Obj

def suspN (m : ℕ) (X : Obj.{u} 𝕜 G) : Obj.{u} 𝕜 G where
  alg := X.alg.susp m
  admissible := by
    have := UniformSpace.secondCountable_of_separable X.alg.carrier
    exact ⟨Suspension.preservesStar_suspensionAction X.alg.action m,
      Suspension.isCStar_c0 X.admissible.2.1, inferInstanceAs (SeparableSpace C₀(openCube m, X.alg.carrier))⟩
  continuous := Suspension.stronglyContinuous_suspensionAction X.alg.action m

abbrev susp (X : Obj.{u} 𝕜 G) : Obj.{u} 𝕜 G := X.suspN 1

theorem susp_carrier (X : Obj.{u} 𝕜 G) : X.susp.alg.carrier = Susp 1 X.alg.carrier := rfl

end Obj

namespace EquivHom

def suspN (m : ℕ) {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) : EquivHom (X.suspN m) (Y.suspN m) where
  toHom := suspHom f.toHom f.norm_le m
  equivariant g a := ZeroAtInftyContinuousMap.ext fun x =>
    f.equivariant g ((show Susp m X.alg.carrier from a) x)

@[simp] theorem suspN_apply (m : ℕ) {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) (a : Susp m X.alg.carrier)
    (x : openCube m) : (show Susp m Y.alg.carrier from (f.suspN m).toHom a) x = f.toHom (a x) := rfl

abbrev susp {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) : EquivHom X.susp Y.susp := f.suspN 1

@[simp] theorem susp_apply {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) (a : Susp 1 X.alg.carrier)
    (x : openCube 1) : (show Susp 1 Y.alg.carrier from f.susp.toHom a) x = f.toHom (a x) := rfl

end EquivHom

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def suspClassesN (m : ℕ) {X Y : Obj.{u} 𝕜 G} (x : X ⟶ Y) : (X.suspN m) ⟶ (Y.suspN m) :=
  Suspension.classes Y.admissible.2.1 m x

@[simp] theorem suspClassesN_cls (m : ℕ) {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) :
    suspClassesN m (cls c) = cls (X := (X.suspN m)) (Y := (Y.suspN m)) (Suspension.suspCycle Y.admissible.2.1 m c) := rfl

theorem suspClassesN_ofHom (m : ℕ) {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) :
    suspClassesN m (ofHom f) = ofHom (f.suspN m) := by
  rw [ofHom_eq_cls_selfHomCycle, suspClassesN_cls]
  symm
  apply ofHom_eq_of_isHomomorphismCycle
  exact ⟨ContinuousLinearMap.id 𝕜 _, Function.surjective_id, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, by apply Subtype.ext; ext x; rfl, by apply Subtype.ext; ext x; rfl⟩

theorem suspClassesN_comp (m : ℕ) {X Y Z : Obj.{u} 𝕜 G} (a : X ⟶ Y) (b : Y ⟶ Z) :
    suspClassesN m (a ≫ b) = suspClassesN m a ≫ suspClassesN m b := by
  obtain ⟨⟨c,d,z⟩, rfl, rfl, h⟩ := exists_isKasparovProduct a b
  change suspClassesN m (cls c ≫ cls d) = suspClassesN m (cls c) ≫ suspClassesN m (cls d)
  rw [comp_eq_of_isKasparovProduct c d z h, suspClassesN_cls, suspClassesN_cls, suspClassesN_cls]
  exact (comp_eq_of_isKasparovProduct _ _ _ (Suspension.suspProductN m h)).symm

def suspensionN (m : ℕ) : Obj.{u} 𝕜 G ⥤ Obj.{u} 𝕜 G where
  obj X := (X.suspN m)
  map x := suspClassesN m x
  map_id X := by
    rw [← ofHom_id, suspClassesN_ofHom, ← ofHom_id]
    congr 1
  map_comp := suspClassesN_comp m

instance suspensionN_additive (m : ℕ) : (suspensionN m : Obj.{u} 𝕜 G ⥤ Obj.{u} 𝕜 G).Additive where
  map_add := by
    intro X Y f g
    obtain ⟨c, rfl⟩ := cls_surjective f
    obtain ⟨d, rfl⟩ := cls_surjective g
    change suspClassesN m (cls c + cls d) = suspClassesN m (cls c) + suspClassesN m (cls d)
    rw [cls_add_cls, suspClassesN_cls, suspClassesN_cls, suspClassesN_cls]
    have : Fact (IsCStar 𝕜 (Susp m Y.alg.carrier)) := ⟨Suspension.isCStar_c0 Y.admissible.2.1⟩
    exact (Suspension.sumEquivN m Y.admissible.2.1 c d).mk_eq.trans
      (cls_add_cls (X := (X.suspN m)) (Y := (Y.suspN m))
        (Suspension.suspCycle Y.admissible.2.1 m c) (Suspension.suspCycle Y.admissible.2.1 m d)).symm

abbrev suspClasses {X Y : Obj.{u} 𝕜 G} (x : X ⟶ Y) : X.susp ⟶ Y.susp := suspClassesN 1 x

@[simp] theorem suspClasses_cls {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) :
    suspClasses (cls c) = cls (X := X.susp) (Y := Y.susp) (Suspension.suspCycle Y.admissible.2.1 1 c) := rfl

theorem suspClasses_ofHom {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) :
    suspClasses (ofHom f) = ofHom f.susp := suspClassesN_ofHom 1 f

theorem suspClasses_comp {X Y Z : Obj.{u} 𝕜 G} (a : X ⟶ Y) (b : Y ⟶ Z) :
    suspClasses (a ≫ b) = suspClasses a ≫ suspClasses b := suspClassesN_comp 1 a b

abbrev suspension : Obj.{u} 𝕜 G ⥤ Obj.{u} 𝕜 G := suspensionN 1

instance suspension_additive : (suspension : Obj.{u} 𝕜 G ⥤ Obj.{u} 𝕜 G).Additive :=
  suspensionN_additive 1

theorem suspension_obj (X : Obj.{u} 𝕜 G) : suspension.obj X = X.susp := rfl

theorem suspension_map_ofHom {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) :
    suspension.map (ofHom f) = ofHom f.susp := suspClasses_ofHom f

end Bost.KK
