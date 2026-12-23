module

public import Bost.Amenable.ProperSupportEvaluation
public import Bost.KK.Proper.Homotopy

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

open Bost.Analytic Bost.KK Bost.Statement Bost.KK.Proper
open MeyerNest.Loop MeyerNest.KKCone Factorization unitInterval

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
    (P : ProperSupportedObject.{u,v} G)

local notation "A" => P.obj.alg.carrier
local notation "X" => P.space

variable {R S T : SubMulAction G P.space} (d : Division R S T)
    (hR : IsOpen (R : Set P.space)) (hS : IsOpen (S : Set P.space)) (hT : IsOpen (T : Set P.space))

def supportCommon (S T : SubMulAction G X) :
    EquivHom (P.supportObject (S ⊓ T)) (prodObj (P.supportObject S) (P.supportObject T)) :=
  prodLift _ _ (P.includeSupport inf_le_left) (P.includeSupport inf_le_right)

def supportFirst :
    EquivHom (prodObj (P.supportObject S) (P.supportObject T)) (P.supportObject R) :=
  (prodFst _ _).comp (P.includeSupport d.left)

def supportSecond :
    EquivHom (prodObj (P.supportObject S) (P.supportObject T)) (P.supportObject R) :=
  (prodSnd _ _).comp (P.includeSupport d.right)

omit [SecondCountableTopology G] in
theorem supportSame : (P.supportCommon S T).comp (P.supportFirst d) =
    (P.supportCommon S T).comp (P.supportSecond d) := by
  apply EquivHom.ext
  intro a
  rfl

def supportFromCone : EquivHom (MeyerNest.KKCone.obj (P.supportCommon S T)) (P.supportObject R).susp :=
  joinPaths _ _ _ (P.supportSame d)

def supportCenter : EquivHom (P.supportObject R).susp (P.supportObject (S ⊓ T)) :=
  P.evaluateSupport d.time (ContinuousMap.id I) (hS.inter hT) d.toBoth d.invariant

def supportPart (t : I) : EquivHom (P.supportObject R).susp
    (prodObj (P.supportObject S) (P.supportObject T)) :=
  prodLift _ _ (P.evaluateSupport d.time (Division.leftTime t) hS (d.toLeft t) d.invariant)
    (P.evaluateSupport d.time (Division.rightTime t) hT (d.toRight t) d.invariant)

variable (a : (P.supportObject R).susp.alg.carrier)

omit [SecondCountableTopology G] in
theorem supportPart_continuous : Continuous (fun t => (P.supportPart d hS hT t).toHom a) :=
  (P.continuous_evaluateSupport d.time hS d.invariant Division.leftTime Division.leftTime.continuous d.toLeft a).prodMk
    (P.continuous_evaluateSupport d.time hT d.invariant Division.rightTime Division.rightTime.continuous d.toRight a)

omit [SecondCountableTopology G] in
theorem supportPart_zero : (P.supportPart d hS hT 0).toHom a=0 := by
  apply Prod.ext
  · apply Subtype.ext
    apply P.pointQuot_ext
    intro x
    rw [show P.pointQuot x ((P.supportPart d hS hT 0).toHom a).1.val =
      P.pointQuot x (P.supportValues a (cut (0-1+(d.time x).val))) from
        P.supportSample_fiber d.time (Division.leftTime 0) hS (d.toLeft 0) a x]
    have he : cut (0-1+(d.time x).val)=0 := Set.projIcc_of_le_left _ (by linarith [(d.time x).prop.2])
    exact congrArg (P.pointQuot x)
      ((congrArg (P.supportValues a) he).trans (P.supportValues_zero a))
  · apply Subtype.ext
    apply P.pointQuot_ext
    intro x
    rw [show P.pointQuot x ((P.supportPart d hS hT 0).toHom a).2.val =
      P.pointQuot x (P.supportValues a (cut (1-0+(d.time x).val))) from
        P.supportSample_fiber d.time (Division.rightTime 0) hT (d.toRight 0) a x]
    have he : cut (1-0+(d.time x).val)=1 := Set.projIcc_of_right_le _ (by linarith [(d.time x).prop.1])
    exact congrArg (P.pointQuot x)
      ((congrArg (P.supportValues a) he).trans (P.supportValues_one a))

omit [SecondCountableTopology G] in
theorem supportPart_one : (P.supportPart d hS hT 1).toHom a=
    (P.supportCommon S T).toHom ((P.supportCenter d hS hT).toHom a) := by
  apply Prod.ext
  · apply Subtype.ext
    apply P.pointQuot_ext
    intro x
    change P.pointQuot x (P.supportSample d.time (Division.leftTime 1) hS (d.toLeft 1) a).val =
      P.pointQuot x (P.supportSample d.time (ContinuousMap.id I) (hS.inter hT) d.toBoth a).val
    rw [P.supportSample_fiber,P.supportSample_fiber]
    change P.pointQuot x (P.supportValues a (cut (1-1+(d.time x).val))) =
      P.pointQuot x (P.supportValues a (d.time x))
    rw [sub_self,zero_add,cut_coe]
  · apply Subtype.ext
    apply P.pointQuot_ext
    intro x
    change P.pointQuot x (P.supportSample d.time (Division.rightTime 1) hT (d.toRight 1) a).val =
      P.pointQuot x (P.supportSample d.time (ContinuousMap.id I) (hS.inter hT) d.toBoth a).val
    rw [P.supportSample_fiber,P.supportSample_fiber]
    change P.pointQuot x (P.supportValues a (cut (1-1+(d.time x).val))) =
      P.pointQuot x (P.supportValues a (d.time x))
    rw [sub_self,zero_add,cut_coe]

def supportToCone :
    EquivHom (P.supportObject R).susp (MeyerNest.KKCone.obj (P.supportCommon S T)) :=
  intoCone _ (P.supportCenter d hS hT) (P.supportPart d hS hT)
    (P.supportPart_continuous d hS hT) (P.supportPart_zero d hS hT) (P.supportPart_one d hS hT)

omit [SecondCountableTopology G] in
theorem supportEval_toCone (t : I) :
    (eval (P.supportCommon S T) t).toHom ((P.supportToCone d hS hT).toHom a)=
      (P.supportPart d hS hT t).toHom a := rfl

def supportDeformPart (s t : I) :
    EquivHom (P.supportObject R).susp (P.supportObject R) :=
  P.evaluateSupport d.time (Division.deformTime (s,t)) hR (d.stays (s,t)) d.invariant

omit [SecondCountableTopology G] in
theorem supportDeformPart_continuous :
    Continuous fun p : I × I => (P.supportDeformPart d hR p.1 p.2).toHom a :=
  P.continuous_evaluateSupport d.time hR d.invariant Division.deformTime Division.deformTime.continuous d.stays a

omit [SecondCountableTopology G] in
theorem supportDeformPart_zero (s : I) : (P.supportDeformPart d hR s 0).toHom a=0 := by
  apply Subtype.ext
  apply P.pointQuot_ext
  intro x
  change P.pointQuot x (P.supportSample d.time (Division.deformTime (s,0)) hR (d.stays (s,0)) a).val=_
  rw [P.supportSample_fiber]
  have he : Division.deformTime (s,0) (d.time x)=0 := by
    change cut ((1-s.val)*0+s.val*(2*0-1+(d.time x).val))=0
    apply Set.projIcc_of_le_left
    rw [mul_zero,zero_add,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos s.prop.1 (by linarith [(d.time x).prop.2])
  exact congrArg (P.pointQuot x)
    ((congrArg (P.supportValues a) he).trans (P.supportValues_zero a))

omit [SecondCountableTopology G] in
theorem supportDeformPart_one (s : I) : (P.supportDeformPart d hR s 1).toHom a=0 := by
  apply Subtype.ext
  apply P.pointQuot_ext
  intro x
  change P.pointQuot x (P.supportSample d.time (Division.deformTime (s,1)) hR (d.stays (s,1)) a).val=_
  rw [P.supportSample_fiber]
  have he : Division.deformTime (s,1) (d.time x)=1 := by
    change cut ((1-s.val)*1+s.val*(2*1-1+(d.time x).val))=1
    apply Set.projIcc_of_right_le
    linarith [mul_nonneg s.prop.1 (d.time x).prop.1]
  exact congrArg (P.pointQuot x)
    ((congrArg (P.supportValues a) he).trans (P.supportValues_one a))

omit [SecondCountableTopology G] in
theorem supportDeformCurve (s : I) : Continuous fun t => (P.supportDeformPart d hR s t).toHom a :=
  P.continuous_evaluateSupport d.time hR d.invariant (fun t : I => Division.deformTime (s,t))
    (Division.deformTime.continuous.comp (show Continuous (fun t : I => (s,t)) by fun_prop))
    (fun t => d.stays (s,t)) a

def supportDeform (s : I) :
    EquivHom (P.supportObject R).susp (P.supportObject R).susp :=
  into (P.supportDeformPart d hR s)
    (fun a => P.supportDeformCurve d hR a s)
    (fun a => P.supportDeformPart_zero d hR a s) (fun a => P.supportDeformPart_one d hR a s)

omit [SecondCountableTopology G] in
theorem supportDeform_continuous : Continuous fun s => (P.supportDeform d hR s).toHom a := by
  apply continuous_into (P.supportObject R)
  simp only [supportDeform,atTime_into]
  exact P.supportDeformPart_continuous d hR a

omit [SecondCountableTopology G] in
theorem supportDeform_zero : (P.supportDeform d hR 0).toHom a=a := by
  apply atTime_injective (P.supportObject R)
  intro t
  rw [supportDeform,atTime_into]
  apply Subtype.ext
  apply P.pointQuot_ext
  intro x
  change P.pointQuot x (P.supportSample d.time (Division.deformTime (0,t)) hR (d.stays (0,t)) a).val =
    P.pointQuot x (P.supportValues a t)
  rw [P.supportSample_fiber]
  change P.pointQuot x (P.supportValues a (cut ((1-0)*t.val+0*(2*t.val-1+(d.time x).val))))=_
  rw [zero_mul,add_zero,sub_zero,one_mul,cut_coe]

omit [SecondCountableTopology G] in
theorem supportDeform_one_at (t : I) (x : X) :
    P.pointQuot x (P.supportValues ((P.supportDeform d hR 1).toHom a) t)=
      P.pointQuot x (P.supportValues a (cut (2*t.val-1+(d.time x).val))) := by
  change P.pointQuot x (((atTime (P.supportObject R) t).toHom ((P.supportDeform d hR 1).toHom a)).val)=_
  rw [supportDeform,atTime_into]
  change P.pointQuot x (P.supportSample d.time (Division.deformTime (1,t)) hR (d.stays (1,t)) a).val=_
  rw [P.supportSample_fiber]
  change P.pointQuot x (P.supportValues a (cut ((1-1)*t.val+1*(2*t.val-1+(d.time x).val))))=_
  rw [sub_self,zero_mul,zero_add,one_mul]

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
