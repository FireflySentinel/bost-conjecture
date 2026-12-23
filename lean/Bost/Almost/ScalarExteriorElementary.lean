module

public import Bost.Almost.GradedScalarCollapse
public import Bost.Almost.ScalarExteriorModel
public import Bost.KK.External.Cycle
public import Bost.KK.External.GeneralCycle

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

def scalarExteriorTransport (c : ContinuousKasparovCycle.{v,0,1,1,w} (β) (β)) :
    ContinuousKasparovCycle.{v,0,0,0,w} ν ν :=
  transportCycle c (E) (rawScalarCoefficientEquiv_equivariant N ν) (rawScalarUnit N)
    (rawScalarUnit_equivariant N ν)

variable (c : ContinuousKasparovCycle.{_,0,0,0,0} (IsometricAction.trivial : IsometricAction ℂ G ℂ)
  (IsometricAction.trivial : IsometricAction ℂ G ℂ))
  {L₀ : Type} [NonUnitalCStarAlgebra L₀]
  {e : ModuleEmbedding (N := N) (L₀ := L₀) c.E.hilbert} (o : OperatorEmbedding e)
  {δ : IsometricAction ℂ G L₀} [δ.PreservesStar] (equiv : EquivariantEmbedding e δ)

local notation "z" => exterior c o ν equiv
local notation "Z" => scalarExteriorTransport ν (exterior c o ν equiv)
local notation "y" => exteriorElem c o ν equiv
local notation "τ" => transportElem (z) (E) (rawScalarCoefficientEquiv_equivariant N ν) (rawScalarUnit N)
  (rawScalarUnit_equivariant N ν)

def scalarExteriorElem (v : c.E.hilbert.V) (n : N) : (Z).E.hilbert.V := (τ) ((y) v n)

theorem scalarExteriorElem_dense :
    Dense (Submodule.span ℂ (Set.range fun p : c.E.hilbert.V × N => scalarExteriorElem ν c o equiv p.1 p.2) :
      Set (Z).E.hilbert.V) :=
  transportElem_dense (z) (E) (rawScalarCoefficientEquiv_equivariant N ν) (rawScalarUnit N)
    (rawScalarUnit_equivariant N ν) (fun p : c.E.hilbert.V × N => (y) p.1 p.2) (exteriorElem_dense c o ν equiv)

theorem scalarExteriorElem_inner (v w : c.E.hilbert.V) (n m : N) :
    (Z).E.hilbert.inner (scalarExteriorElem ν c o equiv v n) (scalarExteriorElem ν c o equiv w m) =
      (c.tensor ν).E.hilbert.inner (c.tensorTmul ν v n) (c.tensorTmul ν w m) := by
  refine (transportElem_inner (z) (E) (rawScalarCoefficientEquiv_equivariant N ν) (rawScalarUnit N)
    (rawScalarUnit_equivariant N ν) ((y) v n) ((y) w m)).trans ?_
  refine (congrArg (rawScalarCollapse N) (exteriorElem_inner c o ν equiv v w n m)).trans ?_
  rw [rawScalarCollapse_elementary,c.tensor_inner_tmul]

theorem scalarExteriorElem_act (k : G) (v : c.E.hilbert.V) (n : N) :
    (Z).E.act k (scalarExteriorElem ν c o equiv v n) = scalarExteriorElem ν c o equiv (c.E.act k v) (ν k n) :=
  congrArg (τ) (exteriorElem_act c o ν equiv k v n)

theorem scalarExteriorElem_representation (a : N) (v : c.E.hilbert.V) (n : N) :
    (Z).representation a (scalarExteriorElem ν c o equiv v n) =
      scalarExteriorElem ν c o equiv (c.representation 1 v) (a*n) := by
  refine (transportElem_representation (z) (E) (rawScalarCoefficientEquiv_equivariant N ν) (rawScalarUnit N)
    (rawScalarUnit_equivariant N ν) a ((y) v n)).trans (congrArg (τ) ?_)
  refine (congrArg (fun t => (z).representation t ((y) v n)) (rawScalarUnit_apply N a)).trans ?_
  exact exteriorElem_representation c o ν equiv 1 a n v

theorem scalarExteriorElem_grading (v : c.E.hilbert.V) (n : N) :
    (Z).grading.val (scalarExteriorElem ν c o equiv v n) = scalarExteriorElem ν c o equiv (c.grading.val v) n :=
  congrArg (τ) (exteriorElem_grading c o ν equiv v n)

theorem scalarExteriorElem_operator (v : c.E.hilbert.V) (n : N) :
    (Z).operator.val (scalarExteriorElem ν c o equiv v n) = scalarExteriorElem ν c o equiv (c.operator.val v) n :=
  congrArg (τ) (exteriorElem_operator c o ν equiv v n)

end Bost.Almost
