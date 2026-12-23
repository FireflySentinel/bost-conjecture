module

public import Bost.KK.Complexify.ClassPull
public import Bost.KK.Complexify.PushWitness
public import Bost.KK.Descent.Push
public import Bost.KK.Descent.Factorization
public import Bost.KK.Descent.Factorization.PushProduct

public noncomputable section
open CategoryTheory

namespace Bost.KK.Complexify

open Analytic Existence Statement

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y Z : Obj.{u} ℝ G}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem push_selfAdjoint (p : X.Cycle Y) (q : X.Cycle Z) (f : EquivHom Y Z)
    (h : KasparovCycle.PushWitness p.toKasparovCycle f.toHom q.toKasparovCycle)
    (hp : star p.operator=p.operator) : star q.operator=q.operator := by
  apply Subtype.ext
  apply Amplify.ext_of_T h.dense
  intro e b
  have hp' := p.E.hilbert.isAdjoint_star p.operator
  rw [hp] at hp'
  exact (Amplify.adjoint_T h.inner h.dense (q.E.hilbert.isAdjoint_star q.operator) hp' h.operator e b).trans
    (h.operator e b).symm

theorem classMap_right (a : X ⟶ Y) (f : EquivHom Y Z) :
    classMap (a ≫ ofHom f)=classMap a ≫ ofHom (complexHom f) := by
  obtain ⟨p,rfl,hp⟩ := exists_sa_cls a
  obtain ⟨q,hq,⟨h⟩⟩ := exists_push p hp f
  let f' := complexHom f
  let P := CKCycle.complexify (compat X) (compat Y) p
  let Q := CKCycle.complexify (compat X) (compat Z) q
  have hP : star P.operator=P.operator := complexify_selfAdjoint p hp
  have hQ : star Q.operator=Q.operator := complexify_selfAdjoint q (push_selfAdjoint p q f h hp)
  have hpq := Factorization.pushWitnessProduct P.toKasparovCycle f'.toHom f'.norm_le f'.equivariant
    (RealCStar.mem_closure_span_mul_star_rclike (obj Z).admissible.2.1) Q.toKasparovCycle hP hQ
    (pushWitness p q f h)
  rw [←hq,classMap_cls,classMap_cls,ofHom_eq_cls_selfHomCycle]
  exact (comp_eq_of_isKasparovProduct P (selfHomCycle f') Q hpq).symm

theorem classMap_comp (a : X ⟶ Y) (b : Y ⟶ Z) : classMap (a ≫ b)=classMap a ≫ classMap b := by
  obtain ⟨s⟩ := nonempty_skandalisFactorization a
  have hr : classMap s.inv ≫ ofHom (complexHom s.θ)=𝟙 (obj X) := by
    rw [←classMap_right,s.inv_hom,classMap_id]
  have hl : ofHom (complexHom s.θ) ≫ classMap a=ofHom (complexHom s.η) := by
    rw [←classMap_left,s.fac,classMap_ofHom]
  have hs : ofHom (complexHom s.θ) ≫ classMap (a ≫ b)=ofHom (complexHom s.η) ≫ classMap b := by
    rw [←classMap_left,←Category.assoc,s.fac,classMap_left]
  calc
    _ = (classMap s.inv ≫ ofHom (complexHom s.θ)) ≫ classMap (a ≫ b) := by rw [hr,Category.id_comp]
    _ = classMap s.inv ≫ (ofHom (complexHom s.η) ≫ classMap b) := by rw [Category.assoc,hs]
    _ = classMap a ≫ classMap b := by rw [←hl,←Category.assoc,←Category.assoc,hr,Category.id_comp]

def functor : Obj.{u} ℝ G ⥤ Obj.{u} ℂ G where
  obj := obj
  map := classMap
  map_id := classMap_id
  map_comp := classMap_comp

def mapIso (e : X ≅ Y) : obj X ≅ obj Y := functor.mapIso e

end Bost.KK.Complexify
