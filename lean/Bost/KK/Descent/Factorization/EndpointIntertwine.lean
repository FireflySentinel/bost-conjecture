module

public import Bost.KK.Descent.Factorization.EndpointUnitaryCore
public import Bost.KK.Descent.Factorization.EndpointUnitaryBase
public import Bost.KK.Descent.Factorization.EndpointCycleClass

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar _root_.Bost.KK.Group TripleModule

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "Q" => (1-evenProjection c)
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance endpointIntertwineCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance endpointIntertwineRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _

set_option backward.isDefEq.respectTransparency false

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem endpoint_apply_matrix (A B C : Matrix (Fin 3) (Fin 3) D)
    (h : A*B=C*A) (x : (W).V) :
    (matrix (M) A).val ((matrix (M) B).val x) =
      (matrix (M) C).val ((matrix (M) A).val x) :=
  congrArg (fun T : (W).adjointable => T.val x)
    ((matrix_mul (M) A B).symm.trans ((congrArg (matrix (M)) h).trans (matrix_mul (M) C A)))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem endpoint_intertwine_action (g : G) (x : (W).V) :
    endpointEquivCLM c ((TripleModule.equiv c.E).act g x) =
      (TripleModule.equiv c.E).act g (endpointEquivCLM c x) := by
  have h := congrArg (fun T : (W).adjointable => T.val ((TripleModule.equiv c.E).act g x))
    (endpointUnitary_equivariant c g)
  change (TripleModule.equiv c.E).act g ((endpointUnitary c).val ((TripleModule.equiv c.E).act g⁻¹
    ((TripleModule.equiv c.E).act g x)))=(endpointUnitary c).val ((TripleModule.equiv c.E).act g x) at h
  rw [← (TripleModule.equiv c.E).act_mul,inv_mul_cancel,(TripleModule.equiv c.E).act_one] at h
  exact h.symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem endpoint_intertwine_grade (x : (W).V) :
    endpointEquivCLM c ((endpointCycle c).grading.val x) =
      (comparisonGrading c).val (endpointEquivCLM c x) := by
  have h := endpoint_apply_matrix c _ _ _ (endpoint_grading_matrix c) x
  rw [matrix_diag_value c (-c.grading) c.grading (-1)] at h
  exact h

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem endpoint_intertwine_rep (a : X.alg.carrier) (x : (W).V) :
    endpointEquivCLM c ((endpointCycle c).representation a x) =
      (comparisonAdjRep c hc ((cycleDiag c hc 1).toHom a)).val (endpointEquivCLM c x) := by
  have h := endpoint_apply_matrix c _ _ _ (endpoint_rep_matrix c a) x
  rw [matrix_diag_value c (repHom c a) 0 0] at h
  change _ = (matrix (M) (comparisonRepMatrix c hc ((cycleDiag c hc 1).toHom a))).val _
  rw [comparisonDiag_rep_one]
  exact h

include hc in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem endpoint_intertwine_op (x : (W).V) :
    endpointEquivCLM c ((endpointCycle c).operator.val x) =
      (matrix (M) (comparisonOperator 0 (c.operator*Q))).val (endpointEquivCLM c x) := by
  have h := endpoint_apply_matrix c _ _ _ (endpoint_op_matrix c hc) x
  rw [matrix_diag_value c (-c.operator) 0 0] at h
  change (endpointUnitary c).val
      ((diagAdj (M) (sumModule (M) (M)) (-c.operator,diagAdj (M) (M) (0,-0))).val x) =
      (matrix (M) (comparisonOperator 0 (c.operator*Q))).val ((endpointUnitary c).val x)
  rw [neg_zero]
  exact h

end Bost.KK.Factorization
