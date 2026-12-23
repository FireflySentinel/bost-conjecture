module

public import Bost.KK.Complexify.ClassMap
public import Bost.KK.Complexify.RealInduced

@[expose] public noncomputable section

open CategoryTheory Set

namespace Bost.KK.Complexify

open Analytic Existence Statement

universe u v


attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G]

def formMap {X : Obj.{u} ℝ G} {Y Z : Obj.{u} ℂ G}
    (R : RealForm X.alg.carrier Y.alg.carrier) (S : RealForm X.alg.carrier Z.alg.carrier)
    (hR : IsCompat (asData R) X.alg.action Y.alg.action)
    (hS : IsCompat (asData S) X.alg.action Z.alg.action) : EquivHom Y Z :=
  extendHom R S hR hS (EquivHom.id X)

theorem formMap_ι {X : Obj.{u} ℝ G} {Y Z : Obj.{u} ℂ G}
    (R : RealForm X.alg.carrier Y.alg.carrier) (S : RealForm X.alg.carrier Z.alg.carrier)
    (hR : IsCompat (asData R) X.alg.action Y.alg.action)
    (hS : IsCompat (asData S) X.alg.action Z.alg.action) (x : X.alg.carrier) :
    (formMap R S hR hS).toHom (R.ι x) = S.ι x :=
  extendHom_ι R S hR hS (EquivHom.id X) x

theorem formMap_inverse {X : Obj.{u} ℝ G} {Y Z : Obj.{u} ℂ G}
    (R : RealForm X.alg.carrier Y.alg.carrier) (S : RealForm X.alg.carrier Z.alg.carrier)
    (hR : IsCompat (asData R) X.alg.action Y.alg.action)
    (hS : IsCompat (asData S) X.alg.action Z.alg.action) :
    (formMap R S hR hS).comp (formMap S R hS hR) = EquivHom.id Y := by
  apply extendHom_ext R
  intro x
  change (formMap S R hS hR).toHom ((formMap R S hR hS).toHom (R.ι x)) = _
  rw [formMap_ι,formMap_ι]
  rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def formIso {X : Obj.{u} ℝ G} {Y Z : Obj.{u} ℂ G}
    (R : RealForm X.alg.carrier Y.alg.carrier) (S : RealForm X.alg.carrier Z.alg.carrier)
    (hR : IsCompat (asData R) X.alg.action Y.alg.action)
    (hS : IsCompat (asData S) X.alg.action Z.alg.action) : Y ≅ Z where
  hom := ofHom (formMap R S hR hS)
  inv := ofHom (formMap S R hS hR)
  hom_inv_id := by rw [← ofHom_comp,formMap_inverse,ofHom_id]
  inv_hom_id := by rw [← ofHom_comp,formMap_inverse,ofHom_id]

def inducedFormIso (K : Subgroup G) [IsClosed (K : Set G)] (X : Obj.{max u v} ℝ K) :
    obj (X.realInd K) ≅ (obj X).ind K :=
  formIso (form (X.realInd K)) (inducedRealForm (K := K) (form X) (compat X))
    (compat (X.realInd K)) (inducedRealForm_compat (K := K) (form X) (compat X))

end Bost.KK.Complexify
