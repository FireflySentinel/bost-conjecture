module

public import Bost.KK.Realify.Functor
public import Bost.KK.Complexify.ClassFunctor
public import Bost.Criterion.Naturality

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.KK.Realify

open Analytic Existence Statement

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def unit (X : Obj.{u} ℝ G) : EquivHom X (obj (Complexify.obj X)) where
  toHom :=
    { toFun := (Complexify.form X).ι
      map_smul' := fun r x => by
        change (Complexify.form X).ι (r • x) =
          (r • (Complexify.form X).ι x : (Complexify.obj X).alg.carrier)
        exact ((Complexify.form X).ι_smul r x).trans
          (by rw [← algebraMap_smul ℂ r ((Complexify.form X).ι x)]; rfl)
      map_zero' := map_zero (Complexify.form X).ι
      map_add' := map_add (Complexify.form X).ι
      map_mul' := map_mul (Complexify.form X).ι
      map_star' := map_star (Complexify.form X).ι }
  equivariant g x := (Complexify.compat X g x).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem liftData (Y : Obj.{u} ℂ G) :
    RealForm.LiftData (A := (obj Y).alg.carrier) (D := Y.alg.carrier) (fun y => y) :=
  ⟨fun _ _ => rfl, fun r y => (algebraMap_smul ℂ r (show Y.alg.carrier from y)).symm,
    fun _ _ => rfl⟩

def counitHom (Y : Obj.{u} ℂ G) :
    (Complexify.obj (obj Y)).alg.carrier →⋆ₙₐ[ℂ] Y.alg.carrier where
  __ := (Complexify.form (obj Y)).lift (liftData Y)
  map_star' := (Complexify.form (obj Y)).lift_star (liftData Y) (fun _ => rfl)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem counitHom_ι (Y : Obj.{u} ℂ G) (y : (obj Y).alg.carrier) :
    counitHom Y ((Complexify.form (obj Y)).ι y) = y :=
  (Complexify.form (obj Y)).lift_ι (liftData Y) y

def counit (Y : Obj.{u} ℂ G) : EquivHom (Complexify.obj (obj Y)) Y where
  toHom := counitHom Y
  equivariant g z := by
    have h (x : (obj Y).alg.carrier) :
        (Complexify.obj (obj Y)).alg.action g ((Complexify.form (obj Y)).ι x) =
          (Complexify.form (obj Y)).ι ((obj Y).alg.action g x) :=
      Complexify.compat (obj Y) g x
    rw [← (Complexify.form (obj Y)).decompose z]
    simp only [map_add, map_smul, IsometricAction.smul_toMonoidHom, h]
    have k (y : (obj Y).alg.carrier) :
        counitHom Y ((Complexify.form (obj Y)).ι ((obj Y).alg.action g y)) =
          Y.alg.action g (counitHom Y ((Complexify.form (obj Y)).ι y)) :=
      (counitHom_ι Y _).trans (congrArg (Y.alg.action g) (counitHom_ι Y y)).symm
    exact congrArg₂ (fun a b => a + Complex.I • b) (k _) (k _)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem unit_natural_hom {X X' : Obj.{u} ℝ G} (f : EquivHom X X') :
    f.comp (unit X') = (unit X).comp (hom (Complexify.complexHom f)) := by
  apply EquivHom.ext
  intro x
  exact (Complexify.complexHom_ι f x).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem counit_natural_hom {Y Y' : Obj.{u} ℂ G} (f : EquivHom Y Y') :
    (Complexify.complexHom (hom f)).comp (counit Y') = (counit Y).comp f := by
  apply Complexify.extendHom_ext (Complexify.form (obj Y))
  intro y
  change counitHom Y' ((Complexify.complexHom (hom f)).toHom ((Complexify.form (obj Y)).ι y)) =
    f.toHom (counitHom Y ((Complexify.form (obj Y)).ι y))
  rw [Complexify.complexHom_ι, counitHom_ι, counitHom_ι]
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem triangle_complex (X : Obj.{u} ℝ G) :
    (Complexify.complexHom (unit X)).comp (counit (Complexify.obj X)) =
      EquivHom.id (Complexify.obj X) := by
  apply Complexify.extendHom_ext (Complexify.form X)
  intro x
  change counitHom (Complexify.obj X)
      ((Complexify.complexHom (unit X)).toHom ((Complexify.form X).ι x)) =
    (Complexify.form X).ι x
  rw [Complexify.complexHom_ι, counitHom_ι]
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem triangle_real (Y : Obj.{u} ℂ G) :
    (unit (obj Y)).comp (hom (counit Y)) = EquivHom.id (obj Y) := by
  apply EquivHom.ext
  intro y
  exact counitHom_ι Y y

private def complexFunctor : Obj.{u} ℝ G ⥤ Obj.{u} ℂ G where
  obj := Complexify.obj
  map := Complexify.classMap
  map_id := Complexify.classMap_id
  map_comp := Complexify.classMap_comp

theorem unit_natural {X X' : Obj.{u} ℝ G} (a : X ⟶ X') :
    a ≫ ofHom (unit X') = ofHom (unit X) ≫ classMap (Complexify.classMap a) := by
  refine Criterion.naturality (U := 𝟭 (Obj.{u} ℝ G)) (V := complexFunctor ⋙ functor)
    (fun A => ofHom (unit A)) (fun f => ?_) a
  change ofHom f ≫ ofHom (unit _) = ofHom (unit _) ≫ classMap (Complexify.classMap (ofHom f))
  rw [Complexify.classMap_ofHom, classMap_ofHom, ← ofHom_comp, ← ofHom_comp, unit_natural_hom]

theorem counit_natural {Y Y' : Obj.{u} ℂ G} (a : Y ⟶ Y') :
    Complexify.classMap (classMap a) ≫ ofHom (counit Y') = ofHom (counit Y) ≫ a := by
  refine Criterion.naturality (U := functor ⋙ complexFunctor) (V := 𝟭 (Obj.{u} ℂ G))
    (fun A => ofHom (counit A)) (fun f => ?_) a
  change Complexify.classMap (classMap (ofHom f)) ≫ ofHom (counit _) = ofHom (counit _) ≫ ofHom f
  rw [classMap_ofHom, Complexify.classMap_ofHom, ← ofHom_comp, ← ofHom_comp, counit_natural_hom]

def homEquiv (X : Obj.{u} ℝ G) (Y : Obj.{u} ℂ G) : (Complexify.obj X ⟶ Y) ≃ (X ⟶ obj Y) where
  toFun a := ofHom (unit X) ≫ classMap a
  invFun b := Complexify.classMap b ≫ ofHom (counit Y)
  left_inv a := by
    change Complexify.classMap (ofHom (unit X) ≫ classMap a) ≫ ofHom (counit Y) = a
    rw [Complexify.classMap_comp, Complexify.classMap_ofHom, Category.assoc, counit_natural,
      ← Category.assoc, ← ofHom_comp, triangle_complex, ofHom_id, Category.id_comp]
  right_inv b := by
    change ofHom (unit X) ≫ classMap (Complexify.classMap b ≫ ofHom (counit Y)) = b
    rw [classMap_comp, classMap_ofHom, ← Category.assoc, ← unit_natural, Category.assoc,
      ← ofHom_comp, triangle_real, ofHom_id, Category.comp_id]

end Bost.KK.Realify
