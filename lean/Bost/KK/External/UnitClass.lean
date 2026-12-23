module

public import Bost.KK.External.CategoryClass
public import Bost.KK.External.TransportClass
public import Bost.KK.External.UnitCycleCompare

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Bost.Analytic Bost.Statement

namespace Bost.KK

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

set_option Elab.async false

theorem compareUnitCycle_class (D : Obj.{u} ℂ G) {α β : IsometricAction ℂ G ℂ}
    (c : ContinuousKasparovCycle.{_, _, _, _, u} α β) :
    cls (X := D) (Y := D) (External.compareUnitCycle D c) = cls (X := D) (Y := D) (c.tensor D.alg.action) := by
  have h := External.unitTensorClass D c
  exact h

theorem transportUnitCycle_class (D : Obj.{u} ℂ G) {α β : IsometricAction ℂ G ℂ}
    (c : ContinuousKasparovCycle.{_, _, _, _, u} α β) :
    cls (X := D) (Y := D) (External.compareUnitCycle D c) =
      ofHom (Obj.unitTensorIn D) ≫ tensorClassMap D (X := Obj.unit) (Y := Obj.unit) (cls (X := (Obj.unit : Obj.{u} ℂ G)) (Y := Obj.unit) (Obj.unitCycle c)) ≫ ofHom (Obj.unitTensorOut D) := by
  let U : Obj.{u} ℂ G := (Obj.unit : Obj.{u} ℂ G).tensor D
  let f : EquivHom D U := Obj.unitTensorIn D
  let g : EquivHom U D := Obj.unitTensorOut D
  let e : IsometricStarAlgebraEquiv ℂ U.alg.carrier D.alg.carrier := by
    have e' := External.unitTensorCoefficientEquiv D.alg.carrier
    exact e'
  have he : ∀ b : U.alg.carrier, e.toLinearIsometryEquiv b = g.toHom b := by
    have h := External.unitTensorCoefficientEquiv_apply D.alg.carrier
    exact h
  let p : U.Cycle U := tensorObjCycle D (X := Obj.unit) (Y := Obj.unit) (Obj.unitCycle c)
  have h := External.transportObjClasses_formula (X := U) (X' := D) (Y := U) (Y' := D) f g e he
    (cls (X := U) (Y := U) p)
  exact h

theorem tensorClassMap_unitCycle (D : Obj.{u} ℂ G) {α β : IsometricAction ℂ G ℂ}
    (c : ContinuousKasparovCycle.{_, _, _, _, u} α β) :
    cls (X := D) (Y := D) (c.tensor D.alg.action) =
      ofHom (Obj.unitTensorIn D) ≫ tensorClassMap D (X := Obj.unit) (Y := Obj.unit) (cls (X := (Obj.unit : Obj.{u} ℂ G)) (Y := Obj.unit) (Obj.unitCycle c)) ≫ ofHom (Obj.unitTensorOut D) :=
  (compareUnitCycle_class D c).symm.trans (transportUnitCycle_class D c)

end Bost.KK
