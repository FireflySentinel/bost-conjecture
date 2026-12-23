module

public import Bost.Almost.ScalarExteriorSpace
public import Bost.LocallyCompact.KasparovCycleEquiv
public import Bost.LocallyCompact.KasparovHomotopyClasses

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

local notation "D" => scalarTensorModule ν c
local notation "g" => smallScalarExterior ν c o equiv
local notation "W" => smallScalarExteriorModule ν c o equiv
local notation "Q" => scalarExteriorModuleIso ν c o equiv
local notation "uW" => scalarExteriorTmul ν c o equiv
local notation "F" => scalarExteriorCompare ν c o equiv

theorem scalarExteriorCompare_intertwines
    (S : (W).V →L[ℂ] (W).V) (T : (D).V →L[ℂ] (D).V)
    (h : ∀ p, (F) (S ((uW) p)) = T ((uD) p)) (x : (W).V) :
    (F) (S x) = T ((F) x) := by
  let J := (F).toLinearIsometry.toContinuousLinearMap
  have he : J.comp S = T.comp J :=
    ext_denseSpan (uW) (scalarExterior_dense ν c o equiv) fun p => by
      change (F) (S ((uW) p)) = T ((F) ((uW) p))
      rw [scalarExteriorCompare_apply]
      exact h p
  exact DFunLike.congr_fun he x

def scalarExteriorCycleEquiv : KasparovCycleEquiv (g).toKasparovCycle (c.tensor ν).toKasparovCycle where
  map := (F).toContinuousLinearEquiv
  right := HilbertModule.equivalenceOfSpanningFamily_right (W) (D) (uW) (uD)
    (scalarExterior_dense ν c o equiv) (c.dense_span_tensorTmul ν) (scalarExterior_inner ν c o equiv)
  inner := HilbertModule.equivalenceOfSpanningFamily_inner (W) (D) (uW) (uD)
    (scalarExterior_dense ν c o equiv) (c.dense_span_tensorTmul ν) (scalarExterior_inner ν c o equiv)
  action k := scalarExteriorCompare_intertwines ν c o equiv ((g).E.act k).toLinearIsometry.toContinuousLinearMap
    ((c.tensor ν).E.act k).toLinearIsometry.toContinuousLinearMap fun ⟨v,n⟩ => by
      change (F) ((g).E.act k ((uW) (v,n))) = _
      rw [scalarExteriorSource_action,scalarExteriorCompare_apply]
      exact (c.tensor_act_tmul ν k v n).symm
  representation a := scalarExteriorCompare_intertwines ν c o equiv ((g).representation a)
    ((c.tensor ν).representation a) fun ⟨v,n⟩ => by
      rw [scalarExteriorSource_rep,scalarExteriorCompare_apply]
      exact (c.tensor_representation_tmul ν a v n).symm
  grading := scalarExteriorCompare_intertwines ν c o equiv (g).grading.val (c.tensor ν).grading.val
    fun ⟨v,n⟩ => by rw [scalarExteriorSource_grading,scalarExteriorCompare_apply,c.tensor_grading_tmul]
  operator := scalarExteriorCompare_intertwines ν c o equiv (g).operator.val (c.tensor ν).operator.val
    fun ⟨v,n⟩ => by rw [scalarExteriorSource_operator,scalarExteriorCompare_apply,c.tensor_operator_tmul]

theorem scalarExteriorClass_of_embedding :
    Quotient.mk (continuousKasparovHomotopySetoid ν ν) (g) = Quotient.mk _ (c.tensor ν) := by
  let : PartialOrder N := CStarAlgebra.spectralOrder N
  let : StarOrderedRing N := CStarAlgebra.spectralOrderedRing N
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨(scalarExteriorCycleEquiv ν c o equiv).continuousHomotopy⟩)

end Bost.Almost
