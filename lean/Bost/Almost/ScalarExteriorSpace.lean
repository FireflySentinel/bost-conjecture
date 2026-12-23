module

public import Bost.Almost.ScalarExteriorElementary
public import Bost.Analytic.DenseHilbertModuleEquivalence

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External Bost.KK.External.TensorModel
open OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.Almost

universe v w

variable {G : Type v} [Group G] [TopologicalSpace G]
    {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]

local notation "α" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local instance : (α).PreservesStar := ⟨fun _ _ => rfl⟩
local notation "β" => minimalAction (α) ν
local notation "E" => rawScalarCoefficientEquiv N

variable (c : ContinuousKasparovCycle.{_,0,0,0,0} (IsometricAction.trivial : IsometricAction ℂ G ℂ)
  (IsometricAction.trivial : IsometricAction ℂ G ℂ))
  {L₀ : Type} [NonUnitalCStarAlgebra L₀]
  {e : ModuleEmbedding (N := N) (L₀ := L₀) c.E.hilbert} (o : OperatorEmbedding e)
  {δ : IsometricAction ℂ G L₀} [δ.PreservesStar] (equiv : EquivariantEmbedding e δ)

local notation "Z" => scalarExteriorTransport ν (exterior c o ν equiv)
local notation "y" => scalarExteriorElem ν c o equiv
local notation "uD" => (fun p : c.E.hilbert.V × N => c.tensorTmul ν (Prod.fst p) (Prod.snd p))

local instance : Small.{0} (Z).E.hilbert.V := smallCycleSpace (Z)

abbrev smallScalarExterior : ContinuousKasparovCycle.{v,0,0,0,0} ν ν := shrinkCycle.{0} (Z)
abbrev smallScalarExteriorModule : HilbertModule.{0,0,0} ℂ N := (smallScalarExterior ν c o equiv).E.hilbert
abbrev scalarTensorModule : HilbertModule.{0,0,0} ℂ N := (c.tensor ν).E.hilbert
abbrev scalarExteriorModuleIso : (smallScalarExteriorModule ν c o equiv).V ≃ₗᵢ[ℂ] (Z).E.hilbert.V :=
  moduleIso.{0} (Z).E.hilbert

local notation "D" => scalarTensorModule ν c
local notation "g" => smallScalarExterior ν c o equiv
local notation "W" => smallScalarExteriorModule ν c o equiv
local notation "Q" => scalarExteriorModuleIso ν c o equiv
def scalarExteriorTmul (p : c.E.hilbert.V × N) : (W).V := (Q).symm ((y) p.1 p.2)

local notation "uW" => scalarExteriorTmul ν c o equiv

theorem scalarExterior_dense : Dense (Submodule.span ℂ (Set.range (uW)) : Set (W).V) := by
  let F := (Q).symm.toLinearIsometry.toContinuousLinearMap
  let L := Submodule.span ℂ (Set.range fun p : c.E.hilbert.V × N => (y) p.1 p.2)
  have hD := (Q).symm.surjective.denseRange.dense_image F.continuous (scalarExteriorElem_dense ν c o equiv)
  change Dense (L.map F.toLinearMap : Set (W).V) at hD
  rw [Submodule.map_span,← Set.range_comp] at hD
  exact hD

theorem scalarExterior_inner (p p' : c.E.hilbert.V × N) :
    (D).inner ((uD) p) ((uD) p') = (W).inner ((uW) p) ((uW) p') := by
  change _ = (Z).E.hilbert.inner ((Q) ((Q).symm ((y) p.1 p.2))) ((Q) ((Q).symm ((y) p'.1 p'.2)))
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  exact (scalarExteriorElem_inner ν c o equiv p.1 p'.1 p.2 p'.2).symm

def scalarExteriorCompare : (W).V ≃ₗᵢ[ℂ] (D).V :=
  HilbertModule.equivalenceOfSpanningFamily (W) (D) (uW) (uD) (scalarExterior_dense ν c o equiv)
    (c.dense_span_tensorTmul ν) (scalarExterior_inner ν c o equiv)

theorem scalarExteriorCompare_apply (p : c.E.hilbert.V × N) :
    scalarExteriorCompare ν c o equiv ((uW) p) = (uD) p :=
  HilbertModule.equivalenceOfSpanningFamily_apply (W) (D) (uW) (uD)
    (scalarExterior_dense ν c o equiv) (c.dense_span_tensorTmul ν) (scalarExterior_inner ν c o equiv) p

theorem scalarExteriorSource_action (k : G) (v : c.E.hilbert.V) (n : N) :
    (g).E.act k ((uW) (v,n)) = (uW) (c.E.act k v,ν k n) := by
  change (Q).symm ((Z).E.act k ((Q) ((Q).symm ((y) v n)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (Q).symm (scalarExteriorElem_act ν c o equiv k v n)

theorem scalarExteriorSource_rep (a : N) (v : c.E.hilbert.V) (n : N) :
    (g).representation a ((uW) (v,n)) = (uW) (c.representation 1 v,a*n) := by
  change (Q).symm ((Z).representation a ((Q) ((Q).symm ((y) v n)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (Q).symm (scalarExteriorElem_representation ν c o equiv a v n)

theorem scalarExteriorSource_grading (v : c.E.hilbert.V) (n : N) :
    (g).grading.val ((uW) (v,n)) = (uW) (c.grading.val v,n) := by
  change (Q).symm ((Z).grading.val ((Q) ((Q).symm ((y) v n)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (Q).symm (scalarExteriorElem_grading ν c o equiv v n)

theorem scalarExteriorSource_operator (v : c.E.hilbert.V) (n : N) :
    (g).operator.val ((uW) (v,n)) = (uW) (c.operator.val v,n) := by
  change (Q).symm ((Z).operator.val ((Q) ((Q).symm ((y) v n)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (Q).symm (scalarExteriorElem_operator ν c o equiv v n)

end Bost.Almost
