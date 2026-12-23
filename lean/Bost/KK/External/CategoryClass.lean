module

public import Bost.KK.External.TensorObject
public import Bost.KK.External.TensorClass
public import Bost.KK.External.ExteriorHomomorphism
public import Bost.KK.External.TransportHomomorphism

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Bost.Analytic Bost.Statement

namespace Bost.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]


abbrev tensorObjCycle (D : Obj.{u} ℂ G) {X Y : Obj.{u} ℂ G} (c : X.Cycle Y) : (X.tensor D).Cycle (Y.tensor D) :=
  External.tensorCycle D.alg.action c

def tensorClassMap (D : Obj.{u} ℂ G) {X Y : Obj.{u} ℂ G} (x : X ⟶ Y) : X.tensor D ⟶ Y.tensor D :=
  External.tensorClasses D.alg.action x

@[simp] theorem tensorClassMap_cls (D : Obj.{u} ℂ G) {X Y : Obj.{u} ℂ G} (c : X.Cycle Y) :
    tensorClassMap D (cls c) = cls (tensorObjCycle D c) := rfl

theorem tensorClassMap_ofHom (D : Obj.{u} ℂ G) {X Y : Obj.{u} ℂ G} (f : EquivHom X Y) :
    tensorClassMap D (ofHom f) = ofHom (Obj.tensorRightHom D f) := by
  obtain ⟨c,hc⟩ := exists_isHomomorphismCycle f
  rw [ofHom_eq_of_isHomomorphismCycle f c hc,tensorClassMap_cls]
  have h := External.TensorModel.exteriorHomomorphism c (External.Linking.operatorEmbedding (N := D.alg.carrier) c.E.hilbert)
    D.alg.action (External.Linking.equivariantEmbedding (N := D.alg.carrier) c.E) f.toHom hc
  let fBig := External.minimalMapBoth f.toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier)
  let a := External.shrinkCoefficientEquiv.{u} (X := OAI.WeakPureInfiniteness.MinimalTensor Y.alg.carrier D.alg.carrier)
  have he : ∀ x, a.toLinearIsometryEquiv (fBig (External.shrinkDown x)) = (Obj.tensorRightHom D f).toHom x := fun _ => rfl
  have h' := External.transport_isHomomorphismCycle (c.exterior D.alg.action) a
    (External.shrinkCoefficientEquiv_equivariant (β := Y.alg.action) D.alg.action) External.shrinkDown
    (External.shrinkDown_equivariant (α := X.alg.action) D.alg.action) fBig (Obj.tensorRightHom D f).toHom he h
  exact (ofHom_eq_of_isHomomorphismCycle _ _ (External.small_isHomomorphismCycle.{u} _ _ h')).symm

theorem tensorClassMap_id (D X : Obj.{u} ℂ G) : tensorClassMap D (𝟙 X) = 𝟙 (X.tensor D) := by
  rw [← ofHom_id, tensorClassMap_ofHom]
  exact congrArg ofHom ((tensorRightStar (D : StarObj.{u} ℂ G)).map_id (X : StarObj.{u} ℂ G))

end Bost.KK
