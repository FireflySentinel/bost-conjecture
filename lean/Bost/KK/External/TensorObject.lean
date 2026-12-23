module

public import Bost.KK.Category
public import Bost.KK.External.Cycle
public import Bost.KK.External.TensorUnit
public import Bost.KK.Induction
public import Bost.Analytic.KasparovCoefficientEquiv
public import OAI.Analysis.WeakInfiniteness.ULiftCStar

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace



namespace Bost

namespace KK

open Analytic Statement

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace Obj

open OAI.WeakPureInfiniteness

def unit : Obj.{u} ℂ G where
  alg := GAlgebra.ofCStar (ULift.{u} ℂ) IsometricAction.trivial
  admissible := ⟨⟨fun _ _ => rfl⟩, isCStar_of_nonUnitalCStarAlgebra _, inferInstanceAs (SeparableSpace (ULift.{u} ℂ))⟩
  continuous := ⟨fun _ => continuous_const⟩

def unitEquiv : IsometricStarAlgebraEquiv ℂ ℂ (unit : Obj.{u} ℂ G).alg.carrier where
  toLinearIsometryEquiv :=
    { toLinearEquiv := (ULift.algEquiv (R := ℂ) (A := ℂ)).symm.toLinearEquiv
      norm_map' := fun _ => rfl }
  map_mul _ _ := rfl
  map_star _ := rfl

def unitDown : (unit : Obj.{u} ℂ G).alg.carrier →⋆ₙₐ[ℂ] ℂ :=
  (uliftStarAlgEquiv (A := ℂ)).toNonUnitalStarAlgHom

def tensor (A D : Obj.{u} ℂ G) : Obj.{u} ℂ G where
  alg := GAlgebra.ofCStar (External.Tensor A.alg.carrier D.alg.carrier)
    (External.tensorAction A.alg.action D.alg.action)
  admissible := GAlgebra.ofCStar_admissible _ _
  continuous := inferInstanceAs (External.tensorAction A.alg.action D.alg.action).StronglyContinuous

def unitCycle {α β : IsometricAction ℂ G ℂ} (c : ContinuousKasparovCycle.{_, _, _, _, u} α β) :
    (unit : Obj.{u} ℂ G).Cycle unit := by
  letI : (unit : Obj.{u} ℂ G).alg.action.StronglyContinuous := (unit : Obj.{u} ℂ G).continuous
  let e := unitEquiv (G := G)
  let d := c.changeCoefficients (δ := (unit : Obj.{u} ℂ G).alg.action) e (fun g z => by rw [ContinuousKasparovCycle.complex_apply]; rfl)
  exact d.homPullback (δ := (unit : Obj.{u} ℂ G).alg.action) (unitDown (G := G)) (fun _ => le_rfl)
    (fun g z => by rw [ContinuousKasparovCycle.complex_apply]; rfl)

def unitTensorIn (D : Obj.{u} ℂ G) : EquivHom D ((unit : Obj.{u} ℂ G).tensor D) where
  toHom := by
    have h := External.unitTensorHom D.alg.carrier
    exact h
  equivariant g x := by
    have h := External.unitTensorHom_equivariant D.alg.carrier D.alg.action g x
    exact h

def unitTensorOut (D : Obj.{u} ℂ G) : EquivHom ((unit : Obj.{u} ℂ G).tensor D) D where
  toHom := by
    have h := External.unitTensorInverse D.alg.carrier
    exact h
  equivariant g x := by
    have h := External.unitTensorInverse_equivariant D.alg.carrier D.alg.action g x
    exact h

def tensorRightHom (D : Obj.{u} ℂ G) {X Y : Obj.{u} ℂ G} (f : EquivHom X Y) :
    EquivHom (X.tensor D) (Y.tensor D) where
  toHom := by
    have h := External.tensorMap f.toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier)
    exact h
  equivariant g x := by
    have h := External.tensorMap_equivariant X.alg.action D.alg.action Y.alg.action D.alg.action
      f.toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier) f.equivariant (fun _ _ => rfl) g
    exact h x

end Obj

def tensorRightStar (D : StarObj.{u} ℂ G) : StarObj.{u} ℂ G ⥤ StarObj.{u} ℂ G where
  obj A := (A : Obj.{u} ℂ G).tensor (D : Obj.{u} ℂ G)
  map f := Obj.tensorRightHom D f
  map_id A := by
    apply EquivHom.ext
    intro a
    have h := External.tensorMap_id (A := (A : Obj.{u} ℂ G).alg.carrier)
      (D := (D : Obj.{u} ℂ G).alg.carrier)
    exact DFunLike.congr_fun h a
  map_comp f g := by
    apply EquivHom.ext
    intro a
    have h := External.tensorMap_comp f.toHom (NonUnitalStarAlgHom.id ℂ (D : Obj.{u} ℂ G).alg.carrier)
      g.toHom (NonUnitalStarAlgHom.id ℂ (D : Obj.{u} ℂ G).alg.carrier)
    exact DFunLike.congr_fun h a

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def tensorUnitIso (D : Obj.{u} ℂ G) : (Obj.unit : Obj.{u} ℂ G).tensor D ≅ D where
  hom := ofHom (Obj.unitTensorOut D)
  inv := ofHom (Obj.unitTensorIn D)
  hom_inv_id := by
    have h : (Obj.unitTensorOut D).comp (Obj.unitTensorIn D) = EquivHom.id _ := by
      apply EquivHom.ext
      intro x
      exact (External.unitEquiv D.alg.carrier).apply_symm_apply x
    exact (ofHom_comp (Obj.unitTensorOut D) (Obj.unitTensorIn D)).symm.trans (congrArg ofHom h)
  inv_hom_id := by
    have h : (Obj.unitTensorIn D).comp (Obj.unitTensorOut D) = EquivHom.id _ := by
      apply EquivHom.ext
      intro x
      exact (External.unitEquiv D.alg.carrier).symm_apply_apply x
    exact (ofHom_comp (Obj.unitTensorIn D) (Obj.unitTensorOut D)).symm.trans (congrArg ofHom h)

end KK

end Bost
