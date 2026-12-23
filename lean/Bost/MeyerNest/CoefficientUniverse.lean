module

public import Bost.KK.External.TransportHomomorphism
public import Bost.KK.External.TransportPush
public import Bost.KK.External.TransportClass
public import Bost.KK.External.CategoryRight
public import Bost.KK.External.TensorCoefficient
public import Bost.KK.Pullback
public import Bost.MeyerNest.KKCone.Basic
public import Bost.KK.Descent.Factorization

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopologicalSpace

namespace Bost.KK.CoefficientUniverse

open Analytic Statement External

universe u w v

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℂ G)

local instance : Small.{w} X.alg.carrier := smallOfSeparable _

abbrev carrier := SmallCStar.{w} X.alg.carrier

def action : IsometricAction ℂ G (carrier.{u,w,v} X) where
  toMonoidHom :=
    { toFun := fun g => (shrinkRingEquiv.trans (X.alg.action.toMonoidHom g)).trans shrinkRingEquiv.symm
      map_one' := RingEquiv.ext fun b => shrinkEquiv.injective (by
        change shrinkEquiv (shrinkEquiv.symm (X.alg.action 1 (shrinkEquiv b))) = shrinkEquiv b
        rw [Equiv.apply_symm_apply,IsometricAction.one_apply])
      map_mul' g h := RingEquiv.ext fun b => shrinkEquiv.injective (by
        change shrinkEquiv (shrinkEquiv.symm (X.alg.action (g*h) (shrinkEquiv b))) =
          shrinkEquiv (shrinkEquiv.symm (X.alg.action g
            (shrinkEquiv (shrinkEquiv.symm (X.alg.action h (shrinkEquiv b))))))
        rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
          IsometricAction.mul_apply])
      }
  norm_toMonoidHom g b := by
    change ‖shrinkEquiv (shrinkEquiv.symm (X.alg.action g (shrinkEquiv b)))‖ = ‖shrinkEquiv b‖
    rw [Equiv.apply_symm_apply,IsometricAction.norm_apply]
  smul_toMonoidHom g r b := shrinkEquiv.injective (by
    change shrinkEquiv (shrinkEquiv.symm (X.alg.action g (shrinkEquiv (r • b)))) =
      shrinkEquiv (r • shrinkEquiv.symm (X.alg.action g (shrinkEquiv b)))
    rw [Equiv.apply_symm_apply,shrink_map_smul,shrink_map_smul,Equiv.apply_symm_apply,
      IsometricAction.map_smul])

theorem down_action (g : G) (b : carrier.{u,w,v} X) :
    shrinkDown (action X g b) = X.alg.action g (shrinkDown b) :=
  Equiv.apply_symm_apply _ _

theorem up_action (g : G) (b : X.alg.carrier) :
    shrinkUp.{w} (X.alg.action g b) = action X g (shrinkUp b) := by
  apply shrinkEquiv.injective
  change shrinkDown (shrinkUp (X.alg.action g b)) = shrinkDown (action X g (shrinkUp b))
  have h : ∀ a : X.alg.carrier, shrinkDown.{w} (shrinkUp a) = a := fun a => Equiv.apply_symm_apply _ _
  rw [down_action,h,h]

instance action_preservesStar : (action.{u,w,v} X).PreservesStar :=
  ⟨fun g b => shrinkEquiv.injective (by
    change shrinkDown (action X g (star b)) = shrinkDown (star (action X g b))
    rw [down_action,map_star shrinkDown,map_star shrinkDown,down_action]
    exact IsometricAction.PreservesStar.map_star (α := X.alg.action) g (shrinkDown b))⟩

instance action_continuous : (action.{u,w,v} X).StronglyContinuous :=
  ⟨fun b => shrinkIsometry.symm.continuous.comp
    (IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) (shrinkDown b))⟩

def obj : Obj.{w} ℂ G where
  alg := GAlgebra.ofCStar (carrier X) (action X)
  admissible := GAlgebra.ofCStar_admissible _ _
  continuous := inferInstanceAs (action.{u,w,v} X).StronglyContinuous

variable {X} {Y Z : Obj.{u} ℂ G}

def hom (f : EquivHom X Y) : EquivHom (obj.{u,w,v} X) (obj Y) where
  toHom := shrinkUp.comp (f.toHom.comp shrinkDown)
  equivariant g b := by
    change shrinkUp (f.toHom (shrinkDown (action X g b))) =
      action Y g (shrinkUp (f.toHom (shrinkDown b)))
    rw [down_action,f.equivariant,up_action]

abbrev coefficientIso (Y : Obj.{u} ℂ G) := shrinkCoefficientEquiv.{w} (X := Y.alg.carrier)

abbrev rawCycle (c : X.Cycle Y) :=
  transportCycle c (coefficientIso.{u,w,v} Y) (up_action Y) shrinkDown.{w} (down_action X)

def cycle (c : X.Cycle Y) : (obj.{u,w,v} X).Cycle (obj Y) :=
  shrinkCycle.{w} (rawCycle.{u,w,v} c)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def classMap : (X ⟶ Y) → (obj.{u,w,v} X ⟶ obj Y) :=
  Quotient.map cycle fun _ _ h => by
    induction h with
    | rel c d h =>
      exact Relation.EqvGen.rel _ _ ⟨smallHomotopy (transportHomotopy
        (coefficientIso.{u,w,v} Y) (up_action Y) shrinkDown.{w} (down_action X) h.some)⟩
    | refl c => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem classMap_cls (c : X.Cycle Y) :
    classMap.{u,w,v} (cls c) = cls (cycle c) := rfl

theorem classMap_ofHom (f : EquivHom X Y) :
    classMap.{u,w,v} (ofHom f) = ofHom (hom f) := by
  rw [ofHom_eq_cls_selfHomCycle f,classMap_cls]
  apply (ofHom_eq_of_isHomomorphismCycle _ _ ?_).symm
  apply small_isHomomorphismCycle
  exact transport_isHomomorphismCycle (selfHomCycle f) (coefficientIso.{u,w,v} Y)
    (up_action Y) shrinkDown.{w} (down_action X) f.toHom (hom f).toHom
    (fun _ => rfl) (isHomomorphismCycle_homCycle Y.admissible.2.1 f.toHom f.norm_le f.equivariant)

theorem classMap_id : classMap.{u,w,v} (𝟙 X) = 𝟙 (obj X) := by
  rw [← ofHom_id X,classMap_ofHom,← ofHom_id (obj X)]
  exact congrArg ofHom (EquivHom.ext fun b => (shrinkEquiv.{w} (X := X.alg.carrier)).symm_apply_apply b)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem cycle_sa (c : X.Cycle Y) (hc : star c.operator = c.operator) :
    star (cycle.{u,w,v} c).operator = (cycle.{u,w,v} c).operator :=
  smallTransport_star_operator c (coefficientIso.{u,w,v} Y) (up_action Y) shrinkDown.{w} (down_action X) hc

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem cycle_eq {A B : Obj.{w} ℂ G} {c d : A.Cycle B}
    (hE : c.E = d.E) (hg : c.grading ≍ d.grading) (hr : c.representation ≍ d.representation)
    (ho : c.operator ≍ d.operator) : c = d := by
  cases c with
  | mk c _ _ _ _ =>
    cases d with
    | mk d _ _ _ _ =>
      cases c
      cases d
      cases hE
      cases hg
      cases hr
      cases ho
      rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem cycle_homPullback (f : EquivHom X Y) (c : Y.Cycle Z) :
    cycle.{u,w,v} (c.homPullback f.toHom f.norm_le f.equivariant) =
      (cycle c).homPullback (hom f).toHom (hom f).norm_le (hom f).equivariant := by
  refine cycle_eq rfl (HEq.rfl) ?_ (HEq.rfl)
  apply heq_of_eq
  apply NonUnitalAlgHom.ext
  intro b
  have h : shrinkDown ((hom.{u,w,v} f).toHom b) = f.toHom (shrinkDown b) :=
    Equiv.apply_symm_apply _ _
  change (shrinkOperator (rawCycle.{u,w,v} c).E.hilbert) (c.representation (f.toHom (shrinkDown b))) =
    (shrinkOperator (rawCycle.{u,w,v} c).E.hilbert) (c.representation (shrinkDown ((hom f).toHom b)))
  rw [h]

theorem classMap_left (f : EquivHom X Y) (a : Y ⟶ Z) :
    classMap.{u,w,v} (ofHom f ≫ a) = ofHom (hom f) ≫ classMap.{u,w,v} a := by
  obtain ⟨c,rfl,hc⟩ := exists_sa_cls a
  rw [cls_comp_homPullback f c hc,classMap_cls,cycle_homPullback,classMap_cls,
    cls_comp_homPullback _ _ (cycle_sa c hc)]

theorem classMap_right (a : X ⟶ Y) (f : EquivHom Y Z) :
    classMap.{u,w,v} (a ≫ ofHom f) = classMap.{u,w,v} a ≫ ofHom (hom f) := by
  obtain ⟨p,rfl,hp⟩ := exists_sa_cls a
  obtain ⟨z,hz,⟨h⟩⟩ := exists_push p hp f
  let h' := transportPushWitness p z shrinkDown.{w} (down_action X) f.toHom (hom.{u,w,v} f).toHom
    (coefficientIso.{u,w,v} Y) (coefficientIso.{u,w,v} Z) (up_action Y) (up_action Z)
    (fun b => congrArg (fun b => shrinkUp.{w} (f.toHom b)) ((shrinkEquiv.{w} (X := Y.alg.carrier)).apply_symm_apply b).symm) h
  have h'' := smallPushWitness.{w} (hom.{u,w,v} f).toHom (rawCycle.{u,w,v} p) (rawCycle.{u,w,v} z) h'
  have hprod := Factorization.pushWitnessProduct (cycle.{u,w,v} p).toKasparovCycle
    (hom.{u,w,v} f).toHom (hom.{u,w,v} f).norm_le (hom.{u,w,v} f).equivariant
    (RealCStar.mem_closure_span_mul_star_rclike (obj.{u,w,v} Z).admissible.2.1)
    (cycle.{u,w,v} z).toKasparovCycle (cycle_sa p hp)
    (cycle_sa z (pushWitness_selfAdjoint p z f h hp)) h''
  rw [← hz,classMap_cls,classMap_cls,ofHom_eq_cls_selfHomCycle]
  exact (comp_eq_of_isKasparovProduct _ _ _ hprod).symm

theorem classMap_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    classMap.{u,w,v} (a ≫ b) = classMap.{u,w,v} a ≫ classMap.{u,w,v} b := by
  obtain ⟨s⟩ := nonempty_skandalisFactorization a
  have hr : classMap.{u,w,v} s.inv ≫ ofHom (hom s.θ) = 𝟙 (obj X) := by
    rw [← classMap_right,s.inv_hom,classMap_id]
  have hl : ofHom (hom s.θ) ≫ classMap.{u,w,v} a = ofHom (hom s.η) := by
    rw [← classMap_left,s.fac,classMap_ofHom]
  have hs : ofHom (hom s.θ) ≫ classMap.{u,w,v} (a ≫ b) =
      ofHom (hom s.η) ≫ classMap.{u,w,v} b := by
    rw [← classMap_left,← Category.assoc,s.fac,classMap_left]
  calc
    _ = (classMap.{u,w,v} s.inv ≫ ofHom (hom s.θ)) ≫ classMap.{u,w,v} (a ≫ b) := by
      rw [hr,Category.id_comp]
    _ = classMap.{u,w,v} s.inv ≫ (ofHom (hom s.η) ≫ classMap.{u,w,v} b) := by
      rw [Category.assoc,hs]
    _ = classMap.{u,w,v} a ≫ classMap.{u,w,v} b := by
      rw [← hl,← Category.assoc,← Category.assoc,hr,Category.id_comp]

def functor : Obj.{u} ℂ G ⥤ Obj.{w} ℂ G where
  obj := obj
  map := classMap
  map_id _ := classMap_id
  map_comp := classMap_comp

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] (q : H →* G) (hq : Continuous q)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] in
theorem obj_pullback (X : Obj.{u} ℂ G) :
    obj.{u,w,_} (X.pullback q hq) = (obj.{u,w,v} X).pullback q hq :=
  rfl

theorem classMap_pullback (f : X ⟶ Y) :
    classMap.{u,w,_} ((KK.pullback q hq).map f) =
      (KK.pullback q hq).map (classMap.{u,w,v} f) := by
  obtain ⟨c,rfl⟩ := cls_surjective f
  rfl

end Bost.KK.CoefficientUniverse
