module

public import Bost.KK.Excision.Local

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped ZeroAtInfty CStarAlgebra Matrix.Norms.L2Operator

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement Criterion Criterion.Universal BottMatrix BottClifford Family Suspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

local instance perturbedOrder : PartialOrder J.alg.carrier := CStarAlgebra.spectralOrder _
local instance perturbedStarOrder : StarOrderedRing J.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance perturbedCStar : Fact (IsCStar ℂ J.alg.carrier) := ⟨J.admissible.2.1⟩
local instance perturbedStarRing : StarRing (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
    (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _

def diagonalOperator : E.pulled.E.hilbert.adjointable := E.diagonalFamily.operator

theorem diagonalOperator_star : star E.diagonalOperator = E.diagonalOperator :=
  E.diagonalFamily.operator_star

theorem diagonalOperator_odd :
    E.pulled.grading * E.diagonalOperator = -(E.diagonalOperator * E.pulled.grading) :=
  Family.operator_odd E.diagonalFamily

theorem diagonalOperator_invariant (g : G) :
    E.pulled.E.translateMap g E.diagonalOperator.val = E.diagonalOperator.val :=
  Family.operator_invariant E.diagonalFamily g

theorem pulled_invariant (g : G) :
    E.pulled.E.translateMap g E.pulled.operator.val = E.pulled.operator.val :=
  Family.operator_invariant E.operatorFamily g

theorem diagonal_local (a : J.alg.carrier) :
    (E.diagonalOperator.val - E.pulled.operator.val) * E.pulled.representation a ∈
      E.pulled.E.hilbert.compactOperators :=
  field_compact_of (B := J) (N := E.dilation) (fun x => (E.defectFamily a x).val)
    (E.continuous_defect a) (E.tendsto_defect a) (E.defect_compact a) _
    fun (v : C₀(openCube 8, (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
      (EuclideanSpace ℂ (Fin 2 × Fin 8))).V)) x => E.defect_apply_eq a x (v x)

theorem diagonal_commutes (a : J.alg.carrier) :
    E.diagonalOperator.val * E.pulled.representation a =
      E.pulled.representation a * E.diagonalOperator.val :=
  ContinuousLinearMap.ext fun (v : C₀(openCube 8, (HilbertTensor.hilb (𝕜 := ℂ)
    E.dilation.hilbert (EuclideanSpace ℂ (Fin 2 × Fin 8))).V)) =>
    ZeroAtInftyContinuousMap.ext fun x => E.commute_apply_eq a x (v x)

end Bost.KK.Excision.SemiSplit
