module

public import Bost.Amenable.ProperVariableTime
public import Bost.KK.Proper.Evaluation

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

open Bost.Analytic Bost.KK Bost.Statement
open MeyerNest.Loop unitInterval

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)

local notation "A" => P.obj.alg.carrier
local notation "X" => P.space

variable [SecondCountableTopology G] {R S : SubMulAction G P.space}

def supportValues (a : (P.supportObject R).susp.alg.carrier) : C(I,A) where
  toFun t := ((atTime (P.supportObject R) t).toHom a).val
  continuous_toFun := continuous_subtype_val.comp (continuous_atTime _ a)

omit [SecondCountableTopology G] in
theorem supportValues_zero (a : (P.supportObject R).susp.alg.carrier) :
    P.supportValues a 0 = 0 := by
  exact congrArg Subtype.val (atTime_zero (P.supportObject R) a)

omit [SecondCountableTopology G] in
theorem supportValues_one (a : (P.supportObject R).susp.alg.carrier) :
    P.supportValues a 1 = 0 := by
  exact congrArg Subtype.val (atTime_one (P.supportObject R) a)

omit [SecondCountableTopology G] in
theorem supportValues_outside (a : (P.supportObject R).susp.alg.carrier) (t : I)
    (x : X) (hx : x ∉ R) : P.pointQuot x (P.supportValues a t)=0 :=
  P.pointQuot_eq_zero_of_supportIdeal R ((atTime (P.supportObject R) t).toHom a).property x hx

omit [SecondCountableTopology G] in
theorem supportValues_action (a : (P.supportObject R).susp.alg.carrier) (t : I) (g : G) :
    P.supportValues ((P.supportObject R).susp.alg.action g a) t = P.obj.alg.action g (P.supportValues a t) := by
  exact congrArg Subtype.val ((atTime (P.supportObject R) t).equivariant g a)

variable (φ : C(P.space,I)) (q : C(I,I)) (hS : IsOpen (S : Set P.space))
    (h : Proper.Lands R S φ q)

def supportSample (a : (P.supportObject R).susp.alg.carrier) :
    (P.supportObject S).alg.carrier :=
  ⟨P.sample (P.supportValues a) (q.comp φ), P.supportIdeal_of_pointQuot_eq_zero S hS (by
    intro y hy
    rw [P.sample_fiber]
    by_cases hr : y∈R
    · rcases h y hr hy with ht|ht
      · rw [show (q.comp φ) y=0 from ht,P.supportValues_zero,map_zero]
      · rw [show (q.comp φ) y=1 from ht,P.supportValues_one,map_zero]
    · exact P.supportValues_outside a _ y hr)⟩

omit [SecondCountableTopology G] in
theorem supportSample_fiber (a : (P.supportObject R).susp.alg.carrier) (x : X) :
    P.pointQuot x (P.supportSample φ q hS h a).val =
      P.pointQuot x (P.supportValues a (q (φ x))) :=
  P.sample_fiber _ _ _

def evaluateSupport (hφ : ∀ (g : G) (x : X), φ (g • x)=φ x) :
    EquivHom (P.supportObject R).susp (P.supportObject S) where
  toHom :=
    { toFun := P.supportSample φ q hS h
      map_zero' := by
        apply Subtype.ext
        apply P.pointQuot_ext
        intro x
        rw [P.supportSample_fiber]
        change P.pointQuot x (((atTime (P.supportObject R) _).toHom 0).val) = _
        rw [map_zero (atTime (P.supportObject R) (q (φ x))).toHom]
        rfl
      map_add' a b := by
        apply Subtype.ext
        apply P.pointQuot_ext
        intro x
        change P.pointQuot x (P.supportSample φ q hS h (a+b)).val =
          P.pointQuot x ((P.supportSample φ q hS h a).val+(P.supportSample φ q hS h b).val)
        rw [map_add,P.supportSample_fiber,P.supportSample_fiber,P.supportSample_fiber]
        change P.pointQuot x (((atTime (P.supportObject R) _).toHom (a+b)).val) = _
        rw [map_add (atTime (P.supportObject R) (q (φ x))).toHom]
        exact map_add (P.pointQuot x) _ _
      map_mul' a b := by
        apply Subtype.ext
        apply P.pointQuot_ext
        intro x
        change P.pointQuot x (P.supportSample φ q hS h (a*b)).val =
          P.pointQuot x ((P.supportSample φ q hS h a).val*(P.supportSample φ q hS h b).val)
        rw [map_mul,P.supportSample_fiber,P.supportSample_fiber,P.supportSample_fiber]
        change P.pointQuot x (((atTime (P.supportObject R) _).toHom (a*b)).val) = _
        rw [map_mul (atTime (P.supportObject R) (q (φ x))).toHom]
        exact map_mul (P.pointQuot x) _ _
      map_smul' c a := by
        apply Subtype.ext
        apply P.pointQuot_ext
        intro x
        change P.pointQuot x (P.supportSample φ q hS h (c • a)).val =
          P.pointQuot x (c • (P.supportSample φ q hS h a).val)
        rw [map_smul,P.supportSample_fiber,P.supportSample_fiber]
        change P.pointQuot x (((atTime (P.supportObject R) _).toHom (c • a)).val) = _
        rw [map_smul (atTime (P.supportObject R) (q (φ x))).toHom]
        exact map_smul (P.pointQuot x) _ _
      map_star' a := by
        apply Subtype.ext
        apply P.pointQuot_ext
        intro x
        change P.pointQuot x (P.supportSample φ q hS h (star a)).val =
          P.pointQuot x (star (P.supportSample φ q hS h a).val)
        rw [map_star,P.supportSample_fiber,P.supportSample_fiber]
        change P.pointQuot x (((atTime (P.supportObject R) _).toHom (star a)).val) = _
        rw [map_star (atTime (P.supportObject R) (q (φ x))).toHom]
        exact map_star (P.pointQuot x) _ }
  equivariant g a := by
    apply Subtype.ext
    apply P.pointQuot_ext
    intro x
    change P.pointQuot x (P.supportSample φ q hS h ((P.supportObject R).susp.alg.action g a)).val =
      P.pointQuot x (P.obj.alg.action g (P.supportSample φ q hS h a).val)
    rw [P.supportSample_fiber,P.supportValues_action]
    apply P.pointQuot_eq_action
    rw [P.supportSample_fiber,hφ]

omit [SecondCountableTopology G] in
theorem continuous_evaluateSupport (hφ : ∀ (g : G) (x : X), φ (g • x)=φ x)
    {Z : Type*} [TopologicalSpace Z] (p : Z→C(I,I)) (hp : Continuous p)
    (hh : ∀ z, Proper.Lands R S φ (p z)) (a : (P.supportObject R).susp.alg.carrier) :
    Continuous (fun z => (P.evaluateSupport φ (p z) hS (hh z) hφ).toHom a) :=
  ((P.continuous_sample (P.supportValues a) φ).comp hp).subtype_mk _

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
