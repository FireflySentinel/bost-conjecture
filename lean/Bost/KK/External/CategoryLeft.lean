module

public import Bost.KK.External.CategoryClass
public import Bost.KK.External.TensorPullback
public import Bost.KK.External.TensorCycleLaws
public import Bost.KK.External.TransportClass
public import Bost.LocallyCompact.KasparovCycleEquiv

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Bost.Analytic Bost.Statement

namespace Bost.KK

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

set_option Elab.async false

theorem tensorClassMap_pullback_cls (D : Obj.{u} ℂ G) {X Y Z : Obj.{u} ℂ G}
    (f : EquivHom X Y) (c : Y.Cycle Z) :
    cls (X := X.tensor D) (Y := Z.tensor D) (tensorObjCycle D (X := X) (Y := Z) (c.homPullback f.toHom f.norm_le f.equivariant)) =
      cls (X := X.tensor D) (Y := Z.tensor D) ((tensorObjCycle D (X := Y) (Y := Z) c).homPullback (Obj.tensorRightHom D f).toHom
        (Obj.tensorRightHom D f).norm_le (Obj.tensorRightHom D f).equivariant) := by
  have h := External.tensorPullbackClass c D.alg.action f.toHom f.equivariant
  exact h

theorem tensorClassMap_left (D : Obj.{u} ℂ G) {X Y Z : Obj.{u} ℂ G} (f : EquivHom X Y) (a : Y ⟶ Z) :
    tensorClassMap D (ofHom f ≫ a) = ofHom (Obj.tensorRightHom D f) ≫ tensorClassMap D a := by
  obtain ⟨c,rfl,hc⟩ := exists_sa_cls a
  let f' : EquivHom (X.tensor D) (Y.tensor D) := Obj.tensorRightHom D f
  let c' : (Y.tensor D).Cycle (Z.tensor D) := tensorObjCycle D (X := Y) (Y := Z) c
  have hleft := External.cls_comp_homPullback (X := Y) (X' := X) (Y := Z) f c hc
  have hs : star c'.operator = c'.operator := by
    have h := External.tensorCycle_star_operator D.alg.action c hc
    exact h
  have hright := External.cls_comp_homPullback (X := Y.tensor D) (X' := X.tensor D) (Y := Z.tensor D) f' c' hs
  have hIso := tensorClassMap_pullback_cls D (X := X) (Y := Y) (Z := Z) f c
  calc
    tensorClassMap D (ofHom f ≫ cls (X := Y) (Y := Z) c) = tensorClassMap D (cls (X := X) (Y := Z) (c.homPullback f.toHom f.norm_le f.equivariant)) := congrArg (tensorClassMap D (X := X) (Y := Z)) hleft
    _ = cls (X := X.tensor D) (Y := Z.tensor D) (tensorObjCycle D (X := X) (Y := Z) (c.homPullback f.toHom f.norm_le f.equivariant)) := rfl
    _ = cls (X := X.tensor D) (Y := Z.tensor D) (c'.homPullback f'.toHom f'.norm_le f'.equivariant) := hIso
    _ = ofHom f' ≫ cls (X := Y.tensor D) (Y := Z.tensor D) c' := hright.symm
    _ = ofHom (Obj.tensorRightHom D f) ≫ tensorClassMap D (cls (X := Y) (Y := Z) c) := rfl

end Bost.KK
