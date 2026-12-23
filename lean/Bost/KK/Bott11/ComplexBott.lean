module

public import Bost.KK.Bott11.Periodicity
public import Bost.KK.Bott11.ComplexPlane
public import Bost.KK.Complexify.ClassFunctor
public import Bost.KK.External.TensorObject
public import Bost.KK.ScalarIndex.Object

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Complex

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence MeyerNest ScalarIndex

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (G : Type v) [Group G] [TopologicalSpace G]

def scalarPart (r : ℝ) : (scalarObj.{u} ℝ G).alg.carrier := ULift.up r

def unitComplexValue (c : (KK.Obj.unit.{u} : KK.Obj.{u} ℂ G).alg.carrier) :
    (Complexify.obj (scalarObj.{u} ℝ G)).alg.carrier :=
  (form (scalarObj ℝ G)).ι (scalarPart G c.down.re) +
    I • (form (scalarObj ℝ G)).ι (scalarPart G c.down.im)

def unitComplexHom : EquivHom (KK.Obj.unit.{u} : KK.Obj.{u} ℂ G)
    (Complexify.obj (scalarObj.{u} ℝ G)) where
  toHom :=
    { toFun := unitComplexValue G
      map_smul' := fun c x => by
        change unitComplexValue G (c • x) = c • unitComplexValue G x
        have h₁ : scalarPart G (c • x).down.re =
            c.re • scalarPart G x.down.re - c.im • scalarPart G x.down.im :=
          ULift.down_injective (Complex.mul_re c x.down)
        have h₂ : scalarPart G (c • x).down.im =
            c.im • scalarPart G x.down.re + c.re • scalarPart G x.down.im :=
          ULift.down_injective ((Complex.mul_im c x.down).trans (add_comm _ _))
        rw [unitComplexValue, unitComplexValue, (form (scalarObj ℝ G)).smul_mk, h₁, h₂]
      map_zero' := by
        have h0 : scalarPart G 0 = 0 := rfl
        change (form (scalarObj ℝ G)).ι (scalarPart G 0) +
          I • (form (scalarObj ℝ G)).ι (scalarPart G 0) = 0
        rw [h0, map_zero, smul_zero, add_zero]
      map_add' := fun x y => by
        have h (a b : ℝ) : scalarPart.{u} G (a + b) = scalarPart G a + scalarPart G b := rfl
        change (form (scalarObj ℝ G)).ι (scalarPart G (x.down.re + y.down.re)) +
            I • (form (scalarObj ℝ G)).ι (scalarPart G (x.down.im + y.down.im)) = _
        rw [h, h, map_add, map_add, smul_add, unitComplexValue, unitComplexValue]
        abel
      map_mul' := fun x y => by
        have h₁ : scalarPart G (x * y).down.re =
            scalarPart G x.down.re * scalarPart G y.down.re -
              scalarPart G x.down.im * scalarPart G y.down.im :=
          ULift.down_injective (Complex.mul_re x.down y.down)
        have h₂ : scalarPart G (x * y).down.im =
            scalarPart G x.down.re * scalarPart G y.down.im +
              scalarPart G x.down.im * scalarPart G y.down.re :=
          ULift.down_injective (Complex.mul_im x.down y.down)
        rw [unitComplexValue, unitComplexValue, unitComplexValue, (form (scalarObj ℝ G)).mul_mk,
          h₁, h₂]
      map_star' := fun x => by
        have h₁ : scalarPart G (star x).down.re = star (scalarPart G x.down.re) :=
          ULift.down_injective rfl
        have h₂ : scalarPart G (star x).down.im = -star (scalarPart G x.down.im) :=
          ULift.down_injective rfl
        rw [unitComplexValue, unitComplexValue, (form (scalarObj ℝ G)).star_mk, h₁, h₂] }
  equivariant g c := by
    have h := (compat (scalarObj.{u} ℝ G)).apply_mk g (scalarPart G c.down.re)
      (scalarPart G c.down.im)
    change unitComplexValue G c =
      (Complexify.obj (scalarObj.{u} ℝ G)).alg.action g (unitComplexValue G c)
    exact h.symm

theorem unitComplexHom_bijective : Function.Bijective (unitComplexHom.{u} G).toHom := by
  constructor
  · intro x y h
    have h' : unitComplexValue G x = unitComplexValue G y := h
    have h₁ := congrArg (form (scalarObj ℝ G)).re h'
    have h₂ := congrArg (form (scalarObj ℝ G)).im h'
    rw [unitComplexValue, unitComplexValue, (form (scalarObj ℝ G)).re_mk,
      (form (scalarObj ℝ G)).re_mk] at h₁
    rw [unitComplexValue, unitComplexValue, (form (scalarObj ℝ G)).im_mk,
      (form (scalarObj ℝ G)).im_mk] at h₂
    exact ULift.down_injective (Complex.ext (congrArg ULift.down h₁) (congrArg ULift.down h₂))
  · intro w
    refine ⟨ULift.up ⟨((form (scalarObj ℝ G)).re w).down, ((form (scalarObj ℝ G)).im w).down⟩, ?_⟩
    change unitComplexValue G
      (ULift.up ⟨((form (scalarObj ℝ G)).re w).down, ((form (scalarObj ℝ G)).im w).down⟩) = w
    exact (form (scalarObj ℝ G)).decompose w

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def unitComplexIso : (KK.Obj.unit.{u} : KK.Obj.{u} ℂ G) ≅ Complexify.obj (scalarObj.{u} ℝ G) :=
  KKCone.isoOfBijective (unitComplexHom G) (unitComplexHom_bijective G)

variable {G}

def complexPlaneBottIso (X : KK.Obj.{u} ℝ G) :
    Complexify.obj X ≅ (Complexify.obj X).susp.susp :=
  Complexify.mapIso (bottIso X) ≪≫ planeSuspIso X

variable (G)

def unitBottIso : (KK.Obj.unit.{u} : KK.Obj.{u} ℂ G) ≅
    (KK.Obj.unit.{u} : KK.Obj.{u} ℂ G).susp.susp :=
  unitComplexIso G ≪≫ complexPlaneBottIso (scalarObj ℝ G) ≪≫
    ((KK.suspensionN 1 ⋙ KK.suspensionN 1).mapIso (unitComplexIso G)).symm

end Bost.KK.Bott11
