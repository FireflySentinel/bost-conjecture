module

public import Bost.KK.Orbit.Adjunction

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open CategoryTheory

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact

universe u v
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] Obj.res Obj.pullback StarObj obj algebra

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) (Y : Obj.{u} 𝕜 G)

abbrev untwistSection (a : C₀(Cosets U,Y.alg.carrier)) : C₀(Cosets U,Y.alg.carrier) :=
  HilbertModule.sectionOfNormBound (fun i => Y.alg.action (representatives U i)⁻¹ (a i)) a 1
    (fun i => by rw [Y.alg.action.norm_apply,one_mul])

def untwistHomRaw : C₀(Cosets U,Y.alg.carrier) →⋆ₙₐ[𝕜] C₀(Cosets U,Y.alg.carrier) where
  toFun := untwistSection U Y
  map_zero' := ZeroAtInftyContinuousMap.ext fun i => map_zero (Y.alg.action (representatives U i)⁻¹)
  map_add' a b := ZeroAtInftyContinuousMap.ext fun i => map_add (Y.alg.action (representatives U i)⁻¹) (a i) (b i)
  map_mul' a b := ZeroAtInftyContinuousMap.ext fun i => map_mul (Y.alg.action (representatives U i)⁻¹) (a i) (b i)
  map_smul' r a := ZeroAtInftyContinuousMap.ext fun i => Y.alg.action.map_smul (representatives U i)⁻¹ r (a i)
  map_star' a := ZeroAtInftyContinuousMap.ext fun i => Y.admissible.1.map_star (representatives U i)⁻¹ (a i)

omit [LocallyCompactSpace G] [T2Space G] in
theorem twist_untwist (a : C₀(Cosets U,Y.alg.carrier)) :
    twistHomRaw U Y (untwistHomRaw U Y a) = a := by
  ext i
  change Y.alg.action (representatives U i) (Y.alg.action (representatives U i)⁻¹ (a i)) = a i
  rw [← Y.alg.action.mul_apply,mul_inv_cancel,Y.alg.action.one_apply]

omit [LocallyCompactSpace G] [T2Space G] in
theorem untwist_twist (a : C₀(Cosets U,Y.alg.carrier)) :
    untwistHomRaw U Y (twistHomRaw U Y a) = a := by
  ext i
  change Y.alg.action (representatives U i)⁻¹ (Y.alg.action (representatives U i) (a i)) = a i
  rw [← Y.alg.action.mul_apply,inv_mul_cancel,Y.alg.action.one_apply]

def untwistHom : EquivHom (obj (Cosets U) Y) (indObj U (Y.res U.toSubgroup)) where
  toHom := untwistHomRaw U Y
  equivariant g a := by
    have hInjective : Function.Injective (twistHomRaw U Y) := Function.LeftInverse.injective (untwist_twist U Y)
    apply hInjective
    change twistHomRaw U Y (untwistHomRaw U Y ((obj (Cosets U) Y).alg.action g a)) =
      (twistHom U Y).toHom ((indObj U (Y.res U.toSubgroup)).alg.action g (untwistHomRaw U Y a))
    calc
      _ = (obj (Cosets U) Y).alg.action g a := twist_untwist U Y _
      _ = (obj (Cosets U) Y).alg.action g ((twistHom U Y).toHom (untwistHomRaw U Y a)) :=
        congrArg ((obj (Cosets U) Y).alg.action g) (twist_untwist U Y a).symm
      _ = _ := ((twistHom U Y).equivariant g (untwistHomRaw U Y a)).symm

def twistIso : indObj U (Y.res U.toSubgroup) ≅ obj (Cosets U) Y where
  hom := ofHom (twistHom U Y)
  inv := ofHom (untwistHom U Y)
  hom_inv_id := by
    rw [← ofHom_comp]
    have h : (twistHom U Y).comp (untwistHom U Y) = EquivHom.id _ := by
      exact EquivHom.ext (f := (twistHom U Y).comp (untwistHom U Y))
        (f' := EquivHom.id _) (fun a => untwist_twist U Y a)
    rw [h,ofHom_id]
  inv_hom_id := by
    rw [← ofHom_comp]
    have h : (untwistHom U Y).comp (twistHom U Y) = EquivHom.id _ := by
      exact EquivHom.ext (f := (untwistHom U Y).comp (twistHom U Y))
        (f' := EquivHom.id _) (fun a => twist_untwist U Y a)
    rw [h,ofHom_id]

variable (X : Obj.{u} 𝕜 U)

def baseEvalHom : EquivHom ((indObj U X).res U.toSubgroup) X where
  toHom := {
    toFun := fun a => (show C₀(Cosets U,X.alg.carrier) from a) (origin U)
    map_zero' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl
    map_smul' _ _ := rfl
    map_star' _ := rfl }
  equivariant k a := by
    change indAction U X k.val a (origin U) = X.alg.action k ((show C₀(Cosets U,X.alg.carrier) from a) (origin U))
    rw [indAction_apply,fixes_origin U k.val⁻¹ (U.inv_mem k.property),cocycle_origin]

omit [LocallyCompactSpace G] [T2Space G] in
theorem baseEval_include : (baseInclude U X).comp (baseEvalHom U X) = EquivHom.id X := by
  apply EquivHom.ext
  intro a
  change (show C₀(Cosets U,X.alg.carrier) from (baseInclude U X).toHom a) (origin U) = a
  exact (baseInclude_apply U X a (origin U)).trans (ite_eq_left rfl)

end Bost.KK.Orbit
