module

public import Bost.Almost.FieldCovariance
public import Bost.Almost.DeRhamBanachHomotopy
public import Bost.LocallyCompact.BanachPairOperatorAlgebra

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap MulOpposite
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue.FieldPair

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (P : FieldPair Z)

structure OperatorFamily where
  sectionOp : P.toBanachPair.Operator
  fiber (z : Z) : (P.fiberPair z).Operator
  evaluates : P.Evaluates sectionOp fiber
  module_fiber : ∀ z, (P.fiberPair z).IsModuleOperator (fiber z)

namespace OperatorFamily

variable {P}

def id : P.OperatorFamily :=
  ⟨operatorId _, fun _ => operatorId _, Evaluates.id, fun _ =>
    { left_linear := fun _ _ => rfl
      right_linear := fun _ _ => rfl
      pairing := fun _ _ => rfl }⟩

def add (A B : P.OperatorFamily) : P.OperatorFamily :=
  ⟨A.sectionOp+B.sectionOp, fun z => A.fiber z+B.fiber z,
    A.evaluates.add B.evaluates, fun z => isModuleOperator_add (A.module_fiber z) (B.module_fiber z)⟩

def sub (A B : P.OperatorFamily) : P.OperatorFamily :=
  ⟨A.sectionOp-B.sectionOp, fun z => A.fiber z-B.fiber z,
    A.evaluates.sub B.evaluates, fun z => isModuleOperator_sub (A.module_fiber z) (B.module_fiber z)⟩

def neg (A : P.OperatorFamily) : P.OperatorFamily :=
  ⟨-A.sectionOp, fun z => -A.fiber z, A.evaluates.neg, fun z => isModuleOperator_neg (A.module_fiber z)⟩

def comp (A B : P.OperatorFamily) : P.OperatorFamily :=
  ⟨composeOperator A.sectionOp B.sectionOp, fun z => composeOperator (A.fiber z) (B.fiber z),
    A.evaluates.comp B.evaluates, fun z => compose_isModuleOperator (A.module_fiber z) (B.module_fiber z)⟩

def coeff (c : C(Z,ℂ)) : P.OperatorFamily where
  sectionOp := (P.L.secMul c,P.R.secMul c)
  fiber z := c z • operatorId (P.fiberPair z)
  evaluates := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  module_fiber z := by
    constructor
    · intro a x
      change c z • (a • x)=a • (c z • x)
      exact smul_comm _ _ _
    · intro a x
      change c z • (a • x)=a • (c z • x)
      exact smul_comm _ _ _
    · intro y x
      change P.pair z (c z • y) x=P.pair z y (c z • x)
      rw [map_smul,smul_apply,map_smul]

def pow (A : P.OperatorFamily) : ℕ → P.OperatorFamily
  | 0 => id
  | n+1 => A.comp (pow A n)

def fiberProduct (A : P.OperatorFamily) (z : Z) : (P.fiberPair z).OperatorProduct :=
  (op (A.fiber z).1,(A.fiber z).2)

def sectionProduct (A : P.OperatorFamily) : P.toBanachPair.OperatorProduct :=
  (op A.sectionOp.1,A.sectionOp.2)

omit [T2Space Z] in
theorem sectionProduct_norm (A : P.OperatorFamily) : ‖A.sectionProduct‖=‖A.sectionOp‖ := rfl

omit [T2Space Z] in
theorem fiberProduct_norm (A : P.OperatorFamily) (z : Z) : ‖A.fiberProduct z‖=‖A.fiber z‖ := rfl

theorem inverse_pair_module (E : BanachPair ℂ ℂ) (U : E.OperatorProductˣ)
    (h : E.IsModuleOperator (E.operatorComponents U.val)) :
    E.IsModuleOperator (E.operatorComponents U⁻¹.val) := by
  let A := E.operatorComponents U.val
  let B := E.operatorComponents U⁻¹.val
  have hAB : composeOperator A B = operatorId E := congrArg E.operatorComponents U.mul_inv
  have hBA : composeOperator B A = operatorId E := congrArg E.operatorComponents U.inv_mul
  have hL (y : E.Left) : A.1 (B.1 y)=y := congrArg (fun T : E.Operator => T.1 y) hBA
  have hR (x : E.Right) : A.2 (B.2 x)=x := congrArg (fun T : E.Operator => T.2 x) hAB
  have hL' (y : E.Left) : B.1 (A.1 y)=y := congrArg (fun T : E.Operator => T.1 y) hAB
  have hR' (x : E.Right) : B.2 (A.2 x)=x := congrArg (fun T : E.Operator => T.2 x) hBA
  constructor
  · intro a y
    change B.1 (E.left a y)=E.left a (B.1 y)
    apply (show Function.Injective A.1 from Function.LeftInverse.injective hL')
    rw [hL,h.left_linear,hL]
  · intro a x
    change B.2 (E.right a x)=E.right a (B.2 x)
    apply (show Function.Injective A.2 from Function.LeftInverse.injective hR')
    rw [hR,h.right_linear,hR]
  · intro y x
    change E.pairing (B.1 y) x=E.pairing y (B.2 x)
    exact (congrArg (E.pairing (B.1 y)) (hR x)).symm.trans
      ((h.pairing (B.1 y) (B.2 x)).symm.trans (congrArg (fun w => E.pairing w (B.2 x)) (hL y)))

theorem operatorProduct_complete {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (E : BanachPair ℂ A) : CompleteSpace E.OperatorProduct := by
  let : CompleteSpace (E.Left →L[ℂ] E.Left) := inferInstance
  let : CompleteSpace (E.Right →L[ℂ] E.Right) := inferInstance
  let : CompleteSpace (E.Left →L[ℂ] E.Left)ᵐᵒᵖ := CompleteSpace.mulOpposite _
  change CompleteSpace ((E.Left →L[ℂ] E.Left)ᵐᵒᵖ × (E.Right →L[ℂ] E.Right))
  infer_instance

local instance {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] (E : BanachPair ℂ A) :
    CompleteSpace E.OperatorProduct := operatorProduct_complete E

def fiberStepUnit (A : P.OperatorFamily) (z : Z) (h : ‖A.fiber z‖ < 1) :
    (P.fiberPair z).OperatorProductˣ := by
  let : CompleteSpace (P.fiberPair z).OperatorProduct := operatorProduct_complete (P.fiberPair z)
  let : HasSummableGeomSeries (P.fiberPair z).OperatorProduct := inferInstance
  exact Units.oneSub (-A.fiberProduct z) (by rw [norm_neg,fiberProduct_norm]; exact h)

omit [T2Space Z] in
theorem fiberStepUnit_val (A : P.OperatorFamily) (z : Z) (h : ‖A.fiber z‖ < 1) :
    (P.fiberPair z).operatorComponents (A.fiberStepUnit z h).val = (id.add A).fiber z := by
  let : CompleteSpace (P.fiberPair z).OperatorProduct := operatorProduct_complete (P.fiberPair z)
  let : HasSummableGeomSeries (P.fiberPair z).OperatorProduct := inferInstance
  rw [fiberStepUnit,Units.val_oneSub,sub_neg_eq_add]
  rfl

def onePlusUnit (A : P.OperatorFamily) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hA : ∀ z, ‖A.fiber z‖ ≤ r) :
    P.OperatorFamily := by
  let : CompleteSpace P.toBanachPair.OperatorProduct := operatorProduct_complete P.toBanachPair
  let : HasSummableGeomSeries P.toBanachPair.OperatorProduct := inferInstance
  let B := id.add A
  have hnorm : ‖A.sectionProduct‖ < 1 := by
    rw [sectionProduct_norm]
    exact (A.evaluates.norm_le hr0 hA).trans_lt hr
  let u : P.toBanachPair.OperatorProductˣ := Units.oneSub (-A.sectionProduct) (by rwa [norm_neg])
  let v (z : Z) : (P.fiberPair z).OperatorProductˣ :=
    A.fiberStepUnit z ((hA z).trans_lt hr)
  have hu : P.toBanachPair.operatorComponents u.val=B.sectionOp := by
    rw [show u = Units.oneSub (-A.sectionProduct) (by rwa [norm_neg]) from rfl,Units.val_oneSub,sub_neg_eq_add]
    rfl
  have hv (z : Z) : (P.fiberPair z).operatorComponents (v z).val=B.fiber z := by
    exact A.fiberStepUnit_val z ((hA z).trans_lt hr)
  let T := P.toBanachPair.operatorComponents u⁻¹.val
  let f (z : Z) := (P.fiberPair z).operatorComponents (v z)⁻¹.val
  have h1 : composeOperator B.sectionOp T=operatorId P.toBanachPair :=
    hu ▸ congrArg P.toBanachPair.operatorComponents u.mul_inv
  have h2 : composeOperator T B.sectionOp=operatorId P.toBanachPair :=
    hu ▸ congrArg P.toBanachPair.operatorComponents u.inv_mul
  have k1 (z : Z) : composeOperator (B.fiber z) (f z)=operatorId (P.fiberPair z) :=
    hv z ▸ congrArg (P.fiberPair z).operatorComponents (v z).mul_inv
  have k2 (z : Z) : composeOperator (f z) (B.fiber z)=operatorId (P.fiberPair z) :=
    hv z ▸ congrArg (P.fiberPair z).operatorComponents (v z).inv_mul
  refine ⟨T,f,?_,fun z => inverse_pair_module _ (v z) (by rw [hv]; exact B.module_fiber z)⟩
  constructor
  · intro y z
    have h := B.evaluates.left (T.1 y) z
    have h' := congrArg (fun w : P.toBanachPair.Operator => P.L.evalSec z (w.1 y)) h2
    change P.L.evalSec z (B.sectionOp.1 (T.1 y))=P.L.evalSec z y at h'
    have e (x : P.L.Fiber z) : (f z).1 ((B.fiber z).1 x)=x :=
      congrArg (fun w : (P.fiberPair z).Operator => w.1 x) (k1 z)
    exact (e _).symm.trans (congrArg (f z).1 (h.symm.trans h'))
  · intro x z
    have h := B.evaluates.right (T.2 x) z
    have h' := congrArg (fun w : P.toBanachPair.Operator => P.R.evalSec z (w.2 x)) h1
    change P.R.evalSec z (B.sectionOp.2 (T.2 x))=P.R.evalSec z x at h'
    have e (x : P.R.Fiber z) : (f z).2 ((B.fiber z).2 x)=x :=
      congrArg (fun w : (P.fiberPair z).Operator => w.2 x) (k2 z)
    exact (e _).symm.trans (congrArg (f z).2 (h.symm.trans h'))

omit [T2Space Z] in
theorem onePlusUnit_fiber_right (A : P.OperatorFamily) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hA : ∀ z, ‖A.fiber z‖ ≤ r) (z : Z) :
    composeOperator ((A.onePlusUnit hr0 hr hA).fiber z) ((id.add A).fiber z) =
      operatorId (P.fiberPair z) := by
  let u := A.fiberStepUnit z ((hA z).trans_lt hr)
  have he : (P.fiberPair z).operatorComponents u.val=(id.add A).fiber z :=
    A.fiberStepUnit_val z ((hA z).trans_lt hr)
  have hf : (A.onePlusUnit hr0 hr hA).fiber z=(P.fiberPair z).operatorComponents u⁻¹.val := rfl
  rw [hf,← he]
  exact congrArg (P.fiberPair z).operatorComponents u.inv_mul

omit [T2Space Z] in
theorem onePlusUnit_fiber_left (A : P.OperatorFamily) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hA : ∀ z, ‖A.fiber z‖ ≤ r) (z : Z) :
    composeOperator ((id.add A).fiber z) ((A.onePlusUnit hr0 hr hA).fiber z) =
      operatorId (P.fiberPair z) := by
  let u := A.fiberStepUnit z ((hA z).trans_lt hr)
  have he : (P.fiberPair z).operatorComponents u.val=(id.add A).fiber z :=
    A.fiberStepUnit_val z ((hA z).trans_lt hr)
  have hf : (A.onePlusUnit hr0 hr hA).fiber z=(P.fiberPair z).operatorComponents u⁻¹.val := rfl
  rw [hf,← he]
  exact congrArg (P.fiberPair z).operatorComponents u.mul_inv

omit [T2Space Z] in
theorem pow_fiberProduct (A : P.OperatorFamily) (n : ℕ) (z : Z) :
    (A.pow n).fiberProduct z=(A.fiberProduct z)^n := by
  induction n with
  | zero => simp only [pow,id,fiberProduct,pow_zero]; rfl
  | succ n ih =>
    rw [pow,pow_succ']
    change A.fiberProduct z*(A.pow n).fiberProduct z = _
    rw [ih]

end OperatorFamily

end Bost.Lafforgue.FieldPair
