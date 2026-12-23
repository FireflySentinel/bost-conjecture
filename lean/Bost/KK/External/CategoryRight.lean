module

public import Bost.KK.External.CategoryClass
public import Bost.KK.External.TensorCycleLaws
public import Bost.KK.External.TensorClassPush
public import Bost.KK.Descent.Push
public import Bost.KK.Descent.Factorization.PushProduct

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Bost.Analytic Bost.Statement

namespace Bost.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

set_option Elab.async false

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem pushWitness_selfAdjoint {X Y Z : Obj.{u} ℂ G} (p : X.Cycle Y) (z : X.Cycle Z) (f : EquivHom Y Z)
    (h : KasparovCycle.PushWitness p.toKasparovCycle f.toHom z.toKasparovCycle)
    (hp : star p.operator = p.operator) : star z.operator = z.operator := by
  apply Subtype.ext
  apply Amplify.ext_of_T h.dense
  intro x b
  have hp' := p.E.hilbert.isAdjoint_star p.operator
  rw [hp] at hp'
  exact (Amplify.adjoint_T h.inner h.dense (z.E.hilbert.isAdjoint_star z.operator) hp' h.operator x b).trans
    (h.operator x b).symm

theorem tensorClassMap_right (D : Obj.{u} ℂ G) {X Y Z : Obj.{u} ℂ G} (a : X ⟶ Y) (f : EquivHom Y Z) :
    tensorClassMap D (a ≫ ofHom f) = tensorClassMap D a ≫ ofHom (Obj.tensorRightHom D f) := by
  obtain ⟨p,rfl,hp⟩ := exists_sa_cls a
  obtain ⟨z,hz,⟨h⟩⟩ := exists_push p hp f
  have hzsa := pushWitness_selfAdjoint p z f h hp
  let f' := Obj.tensorRightHom D f
  have hh := External.TensorModel.smallExteriorPushProduct p z D.alg.action
    (External.Linking.operatorEmbedding (N := D.alg.carrier) p.E.hilbert)
    (External.Linking.operatorEmbedding (N := D.alg.carrier) z.E.hilbert)
    (External.Linking.equivariantEmbedding (N := D.alg.carrier) p.E)
    (External.Linking.equivariantEmbedding (N := D.alg.carrier) z.E)
    f.toHom h f.equivariant (RealCStar.mem_closure_span_mul_star_rclike (Z.tensor D).admissible.2.1) hp hzsa
  rw [← hz,tensorClassMap_cls,tensorClassMap_cls,ofHom_eq_cls_selfHomCycle]
  exact (comp_eq_of_isKasparovProduct (tensorObjCycle D p) (selfHomCycle f') (tensorObjCycle D z) hh).symm

end Bost.KK
