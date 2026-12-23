module

public import Bost.KK.External.TensorObject
public import Bost.KK.External.CategoryComposition
public import Bost.KK.External.UnitClass

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace

namespace Bost.KK

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]


def tensorRight (D : Obj.{u} ℂ G) : Obj.{u} ℂ G ⥤ Obj.{u} ℂ G where
  obj A := A.tensor D
  map x := tensorClassMap D x
  map_id A := tensorClassMap_id D A
  map_comp a b := tensorClassMap_comp D a b

def tensorRightUnitIso (D : Obj.{u} ℂ G) : (tensorRight D).obj Obj.unit ≅ D := tensorUnitIso D

theorem cls_tensor (D : Obj.{u} ℂ G) {α β : IsometricAction ℂ G ℂ}
    (c : ContinuousKasparovCycle.{_, _, _, _, u} α β) :
    cls (X := D) (Y := D) (c.tensor D.alg.action) =
      (tensorRightUnitIso D).inv ≫ (tensorRight D).map (cls (Obj.unitCycle c)) ≫
        (tensorRightUnitIso D).hom :=
  tensorClassMap_unitCycle D c

end Bost.KK
