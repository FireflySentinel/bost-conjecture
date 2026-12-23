module

public import Bost.KK.External.TensorObject

@[expose] public noncomputable section

open TopologicalSpace

namespace Bost.Criterion.Gamma

open Analytic Statement KK KK.External OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G]

def tensorLeftMap (A : Obj.{u} ℂ G) {B C : Obj.{u} ℂ G} (g : EquivHom B C) :
    EquivHom (A.tensor B) (A.tensor C) where
  toHom := External.tensorMap (NonUnitalStarAlgHom.id ℂ A.alg.carrier) g.toHom
  equivariant k x := by
    have : A.alg.action.PreservesStar := A.admissible.1
    have : B.alg.action.PreservesStar := B.admissible.1
    have : C.alg.action.PreservesStar := C.admissible.1
    exact External.tensorMap_equivariant A.alg.action B.alg.action A.alg.action C.alg.action
      (NonUnitalStarAlgHom.id ℂ A.alg.carrier) g.toHom (fun _ _ => rfl) g.equivariant k x

theorem tensorLeftMap_elementary (A : Obj.{u} ℂ G) {B C : Obj.{u} ℂ G} (g : EquivHom B C)
    (a : A.alg.carrier) (b : B.alg.carrier) :
    (tensorLeftMap A g).toHom (External.shrinkUp (minimalElementary a b)) =
      External.shrinkUp (minimalElementary a (g.toHom b)) :=
  External.tensorMap_elem (NonUnitalStarAlgHom.id ℂ A.alg.carrier) g.toHom a b

end Bost.Criterion.Gamma
