module

public import Bost.KK.Complexify.Object
public import Bost.KK.Existence.ComplexAction

public noncomputable section
open CategoryTheory Complex

namespace Bost.KK.Complexify

open Analytic Existence Statement

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G]

def obj (X : Obj.{u} ℝ G) : Obj.{u} ℂ G := (exists_complexification X).choose

def form (X : Obj.{u} ℝ G) : RealForm X.alg.carrier (obj X).alg.carrier :=
  (exists_complexification X).choose_spec.choose

theorem compat (X : Obj.{u} ℝ G) : IsCompat (asData (form X)) X.alg.action (obj X).alg.action :=
  (exists_complexification X).choose_spec.choose_spec

section Lift
variable {X Y : Obj.{u} ℝ G} {X' Y' : Obj.{u} ℂ G}
  (RX : RealForm X.alg.carrier X'.alg.carrier) (RY : RealForm Y.alg.carrier Y'.alg.carrier)
  (hx : IsCompat (asData RX) X.alg.action X'.alg.action)
  (hy : IsCompat (asData RY) Y.alg.action Y'.alg.action) (f : EquivHom X Y)

private theorem liftData : RealForm.LiftData (fun x => RY.ι (f.toHom x)) :=
  ⟨fun _ _ => by rw [map_add,map_add],fun r x => by rw [map_smul,RY.ι_smul],
    fun _ _ => by rw [map_mul,map_mul]⟩

private def extendStarHom : X'.alg.carrier →⋆ₙₐ[ℂ] Y'.alg.carrier where
  __ := RX.lift (liftData RY f)
  map_star' := RX.lift_star (liftData RY f) (fun _ => by rw [map_star,map_star])

private theorem extendStarHom_apply (x : X'.alg.carrier) :
    extendStarHom RX RY f x = RY.ι (f.toHom (RX.re x)) + I • RY.ι (f.toHom (RX.im x)) := by
  rfl

include hx hy in
private theorem extendStarHom_equivariant (g : G) (x : X'.alg.carrier) :
    extendStarHom RX RY f (X'.alg.action g x) = Y'.alg.action g (extendStarHom RX RY f x) := by
  have hre : RX.re (X'.alg.action g x)=X.alg.action g (RX.re x) := hx.re_apply g x
  have him : RX.im (X'.alg.action g x)=X.alg.action g (RX.im x) := hx.im_apply g x
  rw [extendStarHom_apply,extendStarHom_apply,hre,him,f.equivariant,f.equivariant]
  exact (hy.apply_mk g (f.toHom (RX.re x)) (f.toHom (RX.im x))).symm

def extendHom : EquivHom X' Y' := ⟨extendStarHom RX RY f,extendStarHom_equivariant RX RY hx hy f⟩

theorem extendHom_ι (x : X.alg.carrier) : (extendHom RX RY hx hy f).toHom (RX.ι x)=RY.ι (f.toHom x) :=
  RX.lift_ι (liftData RY f) x

theorem extendHom_re (x : X'.alg.carrier) : RY.re ((extendHom RX RY hx hy f).toHom x)=f.toHom (RX.re x) := by
  change RY.re (extendStarHom RX RY f x)=_
  rw [extendStarHom_apply,RY.re_mk]

theorem extendHom_im (x : X'.alg.carrier) : RY.im ((extendHom RX RY hx hy f).toHom x)=f.toHom (RX.im x) := by
  change RY.im (extendStarHom RX RY f x)=_
  rw [extendStarHom_apply,RY.im_mk]

theorem extendHom_ext {f₁ f₂ : EquivHom X' Y'}
    (eq : ∀ x, f₁.toHom (RX.ι x)=f₂.toHom (RX.ι x)) : f₁=f₂ := by
  apply EquivHom.ext
  intro x
  rw [←RX.decompose x,map_add,map_add,map_smul,map_smul,eq,eq]

def complexHom : EquivHom (obj X) (obj Y) := extendHom (form X) (form Y) (compat X) (compat Y) f

theorem complexHom_ι (x : X.alg.carrier) : (complexHom f).toHom ((form X).ι x)=(form Y).ι (f.toHom x) :=
  extendHom_ι (form X) (form Y) (compat X) (compat Y) f x

theorem complexHom_re (x : (obj X).alg.carrier) :
    (form Y).re ((complexHom f).toHom x)=f.toHom ((form X).re x) :=
  extendHom_re (form X) (form Y) (compat X) (compat Y) f x

theorem complexHom_im (x : (obj X).alg.carrier) :
    (form Y).im ((complexHom f).toHom x)=f.toHom ((form X).im x) :=
  extendHom_im (form X) (form Y) (compat X) (compat Y) f x

end Lift

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def classMap {X Y : Obj.{u} ℝ G} : (X ⟶ Y) → (obj X ⟶ obj Y) :=
  Quotient.map (CKCycle.complexify (compat X) (compat Y))
    (fun _ _ h => Quotient.exact (complexify_eq (compat X) (compat Y) (Quotient.sound h)))

theorem classMap_cls {X Y : Obj.{u} ℝ G} (c : X.Cycle Y) :
    classMap (cls c) = cls (CKCycle.complexify (compat X) (compat Y) c) := by rfl

theorem classMap_ofHom {X Y : Obj.{u} ℝ G} (f : EquivHom X Y) :
    classMap (ofHom f)=ofHom (complexHom f) := by
  obtain ⟨c,hc⟩ := exists_isHomomorphismCycle f
  rw [ofHom_eq_of_isHomomorphismCycle f c hc,classMap_cls]
  exact (ofHom_eq_of_isHomomorphismCycle _ _
    (isHomomorphism (compat X) (compat Y) (extendHom_ι (form X) (form Y) (compat X) (compat Y) f) hc)).symm

theorem classMap_id (X : Obj.{u} ℝ G) : classMap (𝟙 X)=𝟙 (obj X) := by
  rw [←ofHom_id,classMap_ofHom,←ofHom_id]
  apply congrArg ofHom
  apply extendHom_ext (form X)
  intro x
  exact extendHom_ι (form X) (form X) (compat X) (compat X) (EquivHom.id X) x

end Bost.KK.Complexify
