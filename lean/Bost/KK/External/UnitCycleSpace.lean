module

public import Bost.KK.External.TensorObject
public import Bost.KK.External.TensorCycleModel
public import Bost.KK.External.UnitTensorCollapse
public import Bost.KK.External.SpanningMap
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
local notation "f" => Obj.unitTensorIn D
local notation "f'" => Obj.unitTensorOut D

abbrev compareUnitCycle : D.Cycle D :=
  transportCycle (tensorBasic) (e) (fun g b => (f').equivariant g b) (f).toHom (f).equivariant

local notation "W₁" => EquivariantHilbertModule.hilbert (KasparovCycle.E (ContinuousKasparovCycle.toKasparovCycle (compareUnitCycle D c o equiv)))
local notation "W₂" => EquivariantHilbertModule.hilbert (KasparovCycle.E (ContinuousKasparovCycle.toKasparovCycle (c.tensor (ν))))
local notation "sourceTmul" => tensorTmul (basic) o (ν) equiv
local notation "targetTmul" => c.tensorTmul (ν)
local notation "J" => (fun p : c.E.hilbert.V × S => (sourceTmul) (Prod.fst p) (Prod.snd p))
local notation "K" => (fun p : c.E.hilbert.V × S => (targetTmul) (Prod.fst p) (Prod.snd p))

theorem unitTensor_compare_inner (p q : c.E.hilbert.V × S) :
    (W₂).inner ((K) p) ((K) q) = (W₁).inner ((J) p) ((J) q) := by
  have h₁ := c.tensor_inner_tmul (ν) p.1 q.1 p.2 q.2
  have h₂ := tensorCycle_inner_tmul (basic) o (ν) equiv p.1 q.1 p.2 q.2
  have h₃ := unitTensorInverse_elem S ((basic).E.hilbert.inner p.1 q.1) (star p.2*q.2)
  have h₄ := (congrArg (unitTensorInverse S) h₂).trans h₃
  exact h₁.trans h₄.symm

def unitTensorCompare : (W₁).V ≃ₗᵢ[ℂ] (W₂).V :=
  HilbertModule.equivalenceOfSpanningFamily (W₁) (W₂) (J) (K)
    (tensorTmul_dense (basic) o (ν) equiv) (c.dense_span_tensorTmul (ν)) (unitTensor_compare_inner D c o equiv)

theorem unitTensorCompare_apply (x : c.E.hilbert.V) (n : S) :
    unitTensorCompare D c o equiv ((sourceTmul) x n) = (targetTmul) x n :=
  HilbertModule.equivalenceOfSpanningFamily_apply (W₁) (W₂) (J) (K)
    (tensorTmul_dense (basic) o (ν) equiv) (c.dense_span_tensorTmul (ν)) (unitTensor_compare_inner D c o equiv) (x,n)

end Bost.KK.External.TensorModel
