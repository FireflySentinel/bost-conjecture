module

public import Bost.KK.External.UnitCycleSpace
public import Bost.LocallyCompact.KasparovCycleEquiv

@[expose] public section

noncomputable section
open Bost.Analytic Bost.Statement OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap CategoryTheory

namespace Bost.KK.External.TensorModel

universe u v

set_option Elab.async false

variable {G : Type v} [Group G] [TopologicalSpace G] (D : Obj.{u} ℂ G)
  {α β : IsometricAction ℂ G ℂ} (c : ContinuousKasparovCycle.{v,0,0,0,u} α β)

local notation "S" => D.alg.carrier
local notation "e" => unitTensorCoefficientEquiv S
local notation "ν" => D.alg.action
local notation "basic" => Obj.unitCycle c
variable {L₀ : Type u} [NonUnitalCStarAlgebra L₀]
  {emb : ModuleEmbedding (N := D.alg.carrier) (L₀ := L₀) (Obj.unitCycle (G := G) c).E.hilbert}
variable (o : OperatorEmbedding emb)
  {δ : IsometricAction ℂ G L₀} [δ.PreservesStar] (equiv : EquivariantEmbedding emb δ)

local notation "tensorBasic" => smallExterior (basic) o (ν) equiv
local notation "W₁" => EquivariantHilbertModule.hilbert (KasparovCycle.E (ContinuousKasparovCycle.toKasparovCycle (compareUnitCycle D c o equiv)))
local notation "W₂" => EquivariantHilbertModule.hilbert (KasparovCycle.E (ContinuousKasparovCycle.toKasparovCycle (c.tensor (ν))))
local notation "sourceTmul" => tensorTmul (basic) o (ν) equiv
local notation "targetTmul" => c.tensorTmul (ν)
local notation "J" => (fun p : c.E.hilbert.V × S => (sourceTmul) (Prod.fst p) (Prod.snd p))
local notation "K" => (fun p : c.E.hilbert.V × S => (targetTmul) (Prod.fst p) (Prod.snd p))

local notation "F" => LinearIsometry.toContinuousLinearMap (LinearIsometryEquiv.toLinearIsometry (unitTensorCompare D c o equiv))

theorem unitTensorCompare_action (g : G) (x : (W₁).V) :
    F ((compareUnitCycle D c o equiv).E.act g x) = (c.tensor (ν)).E.act g (F x) := by
  have h : (F).comp ((compareUnitCycle D c o equiv).E.act g).toLinearIsometry.toContinuousLinearMap =
      ((c.tensor (ν)).E.act g).toLinearIsometry.toContinuousLinearMap.comp (F) :=
    ext_denseSpan (J) (tensorTmul_dense (basic) o (ν) equiv) fun ⟨v,n⟩ => by
      change unitTensorCompare D c o equiv ((tensorBasic).E.act g ((sourceTmul) v n)) =
        (c.tensor (ν)).E.act g (unitTensorCompare D c o equiv ((sourceTmul) v n))
      have h₀ := tensorCycle_action_tmul (basic) o (ν) equiv g v n
      have h₁ := unitTensorCompare_apply D c o equiv (c.E.act g v) ((ν) g n)
      have h₂ := c.tensor_act_tmul (ν) g v n
      have h₃ := unitTensorCompare_apply D c o equiv v n
      exact (congrArg (unitTensorCompare D c o equiv) h₀).trans
        (h₁.trans (h₂.symm.trans (congrArg ((c.tensor (ν)).E.act g) h₃.symm)))
  exact DFunLike.congr_fun h x

theorem unitTensorCompare_grading (x : (W₁).V) :
    F ((compareUnitCycle D c o equiv).grading.val x) = (c.tensor (ν)).grading.val (F x) := by
  have h : (F).comp (compareUnitCycle D c o equiv).grading.val = (c.tensor (ν)).grading.val.comp (F) :=
    ext_denseSpan (J) (tensorTmul_dense (basic) o (ν) equiv) fun ⟨v,n⟩ => by
      change unitTensorCompare D c o equiv ((tensorBasic).grading.val ((sourceTmul) v n)) =
        (c.tensor (ν)).grading.val (unitTensorCompare D c o equiv ((sourceTmul) v n))
      have h₀ := tensorCycle_grading_tmul (basic) o (ν) equiv v n
      have h₁ := unitTensorCompare_apply D c o equiv (c.grading.val v) n
      have h₂ := c.tensor_grading_tmul (ν) v n
      have h₃ := unitTensorCompare_apply D c o equiv v n
      exact (congrArg (unitTensorCompare D c o equiv) h₀).trans
        (h₁.trans (h₂.symm.trans (congrArg ((c.tensor (ν)).grading.val) h₃.symm)))
  exact DFunLike.congr_fun h x

theorem unitTensorCompare_operator (x : (W₁).V) :
    F ((compareUnitCycle D c o equiv).operator.val x) = (c.tensor (ν)).operator.val (F x) := by
  have h : (F).comp (compareUnitCycle D c o equiv).operator.val = (c.tensor (ν)).operator.val.comp (F) :=
    ext_denseSpan (J) (tensorTmul_dense (basic) o (ν) equiv) fun ⟨v,n⟩ => by
      change unitTensorCompare D c o equiv ((tensorBasic).operator.val ((sourceTmul) v n)) =
        (c.tensor (ν)).operator.val (unitTensorCompare D c o equiv ((sourceTmul) v n))
      have h₀ := tensorCycle_operator_tmul (basic) o (ν) equiv v n
      have h₁ := unitTensorCompare_apply D c o equiv (c.operator.val v) n
      have h₂ := c.tensor_operator_tmul (ν) v n
      have h₃ := unitTensorCompare_apply D c o equiv v n
      exact (congrArg (unitTensorCompare D c o equiv) h₀).trans
        (h₁.trans (h₂.symm.trans (congrArg ((c.tensor (ν)).operator.val) h₃.symm)))
  exact DFunLike.congr_fun h x

theorem unitTensorCompare_rep (a : S) (x : (W₁).V) :
    F ((compareUnitCycle D c o equiv).representation a x) = (c.tensor (ν)).representation a (F x) := by
  have h : (F).comp ((compareUnitCycle D c o equiv).representation a) = ((c.tensor (ν)).representation a).comp (F) :=
    ext_denseSpan (J) (tensorTmul_dense (basic) o (ν) equiv) fun ⟨v,n⟩ => by
      change unitTensorCompare D c o equiv ((tensorBasic).representation (shrinkUp (minimalElementary (1 : ULift.{u} ℂ) a)) ((sourceTmul) v n)) =
        (c.tensor (ν)).representation a (unitTensorCompare D c o equiv ((sourceTmul) v n))
      have h₀ := tensorCycle_rep_tmul (basic) o (ν) equiv (1 : ULift.{u} ℂ) a n v
      have h₁ := unitTensorCompare_apply D c o equiv (c.representation 1 v) (a*n)
      have h₂ := c.tensor_representation_tmul (ν) a v n
      have h₃ := unitTensorCompare_apply D c o equiv v n
      exact (congrArg (unitTensorCompare D c o equiv) h₀).trans
        (h₁.trans (h₂.symm.trans (congrArg ((c.tensor (ν)).representation a) h₃.symm)))
  exact DFunLike.congr_fun h x

def unitTensorCycleEquiv : KasparovCycleEquiv (compareUnitCycle D c o equiv).toKasparovCycle (c.tensor (ν)).toKasparovCycle where
  map := (unitTensorCompare D c o equiv).toContinuousLinearEquiv
  right := HilbertModule.equivalenceOfSpanningFamily_right (W₁) (W₂) (J) (K)
    (tensorTmul_dense (basic) o (ν) equiv) (c.dense_span_tensorTmul (ν)) (unitTensor_compare_inner D c o equiv)
  inner := HilbertModule.equivalenceOfSpanningFamily_inner (W₁) (W₂) (J) (K)
    (tensorTmul_dense (basic) o (ν) equiv) (c.dense_span_tensorTmul (ν)) (unitTensor_compare_inner D c o equiv)
  action := unitTensorCompare_action D c o equiv
  grading := unitTensorCompare_grading D c o equiv
  representation := unitTensorCompare_rep D c o equiv
  operator := unitTensorCompare_operator D c o equiv

def unitTensorHomotopy : ContinuousKasparovHomotopy (compareUnitCycle D c o equiv) (c.tensor (ν)) := by
  letI : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing D.alg.carrier := CStarAlgebra.spectralOrderedRing _
  exact (unitTensorCycleEquiv D c o equiv).continuousHomotopy

theorem unitTensorClass :
    Quotient.mk (continuousKasparovHomotopySetoid D.alg.action D.alg.action) (compareUnitCycle D c o equiv) =
      Quotient.mk _ (c.tensor (ν)) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨unitTensorHomotopy D c o equiv⟩)

end Bost.KK.External.TensorModel
