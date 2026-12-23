module

public import Bost.Almost.ScalarHilbertFredholm
public import Bost.Lafforgue.Banach.Iota

@[expose] public section

noncomputable section
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "M" => scalarFredholmModule (H:=E)

def scalarAdjointableCLM : (E→L[ℂ] E) →L[ℂ] (M).adjointable :=
  LinearMap.mkContinuous
    { toFun := scalarAdjointableOperator
      map_add' a b := Subtype.ext rfl
      map_smul' a b := Subtype.ext rfl }
    1 (fun a => by change ‖a‖≤1*‖a‖; rw [one_mul])

def scalarHilbertPairOp : (E→L[ℂ] E) →L[ℂ] (hilbertPair M).Operator := (hilbertOperator M).comp scalarAdjointableCLM

@[simp] theorem scalarHilbertPairOp_right (T : E→L[ℂ] E) : (scalarHilbertPairOp T).2=T := rfl

theorem scalarHilbertPairOp_left (T : E→L[ℂ] E) : (scalarHilbertPairOp T).1=(Conj.map (star T) : Conj E→L[ℂ] Conj E) := by
  change Conj.map ((M).adjointVal (scalarAdjointableOperator T))= _
  rw [scalarAdjointableOperator_star]

theorem scalarHilbertPairOp_comp (S T : E→L[ℂ] E) : composeOperator (scalarHilbertPairOp S) (scalarHilbertPairOp T)=scalarHilbertPairOp (S*T) := by
  change composeOperator (hilbertOperator M (scalarAdjointableOperator S)) (hilbertOperator M (scalarAdjointableOperator T))= _
  rw [compose_hilbertOperator]
  rfl

theorem scalarHilbertPairOp_one : scalarHilbertPairOp (1:E→L[ℂ] E)=operatorId (hilbertPair M) := hilbertOperator_one M

theorem scalarHilbertPairOp_module (T : E→L[ℂ] E) : (hilbertPair M).IsModuleOperator (scalarHilbertPairOp T) :=
  isModuleOperator_hilbertOperator M _

theorem scalarHilbertPairOp_compact (T : E→L[ℂ] E) (hT : IsCompactOperator T) : scalarHilbertPairOp T ∈ (hilbertPair M).compactOperators :=
  hilbertOperator_mem_compact M (scalarHilbert_memCompact T hT)

end Bost.Lafforgue
