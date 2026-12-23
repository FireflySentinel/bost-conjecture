module

public import Bost.KK.Descent.Factorization.EndpointUnitaryMatrix
public import Bost.KK.Descent.Factorization.EndpointProjection
public import Bost.KK.Descent.Factorization.EndpointMatrixDiag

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

local instance endpointUnitaryCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance endpointUnitaryRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _

set_option backward.isDefEq.respectTransparency false

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem endpoint_grading_matrix :
    endpointUnitaryMatrix c*comparisonRep (-c.grading) c.grading 0 0 (-1) =
      comparisonGrade*endpointUnitaryMatrix c := by
  exact endpointMatrix_grading P Q c.grading (evenProjection_mul_grading c) (otherProjection_mul_grading c)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem endpoint_rep_matrix (a : X.alg.carrier) :
    endpointUnitaryMatrix c*comparisonRep (repHom c a) 0 0 0 0 =
      comparisonRep (Q*repHom c a) 0 0 0 (evenRep c a)*endpointUnitaryMatrix c := by
  obtain ⟨hp,hp',hq,hq'⟩ := positive_projection c a
  have hqp := (projection_cross_zero c).2
  have hqq := liftedProjection_idempotent c 1
  change Q*Q=Q at hqq
  have he : Q*repHom c a*Q=Q*repHom c a := by
    rw [mul_assoc,mul_sub,mul_one,← evenProjection_comm c a,mul_sub,← mul_assoc Q P,hqp,zero_mul,sub_zero]
  have hz : Q*repHom c a*P=0 := by
    rw [mul_assoc,← evenProjection_comm c a,← mul_assoc,hqp,zero_mul]
  have hp' : P*repHom c a*P=P*repHom c a := hp'
  have hq' : P*repHom c a*Q=0 := hq'
  exact endpointMatrix_rep P Q (repHom c a) hp' hq' he hz

include hc in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem endpoint_op_matrix :
    endpointUnitaryMatrix c*comparisonRep (-c.operator) 0 0 0 0 =
      comparisonOperator 0 (c.operator*Q)*endpointUnitaryMatrix c := by
  obtain ⟨hp,hq⟩ := projection_cross_zero c
  have hqq := liftedProjection_idempotent c 1
  change Q*Q=Q at hqq
  have h0 : Q*c.operator*P=Q*c.operator := by rw [mul_assoc,operator_evenProjection,← mul_assoc,hqq]
  have h1 : Q*c.operator*Q=0 := by rw [mul_assoc,evenProjection_operator_right,← mul_assoc,hq,zero_mul]
  have h2 : c.operator*Q*Q=P*c.operator := by rw [mul_assoc,hqq,evenProjection_operator_right]
  have h3 : c.operator*Q*P=0 := by rw [mul_assoc,hq,mul_zero]
  exact endpointMatrix_op P Q c.operator (by rw [star_sub,star_one,evenProjection_star]) hc h0 h1 h2 h3

end Bost.KK.Factorization
