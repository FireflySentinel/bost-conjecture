module

public import Bost.KK.Descent.Factorization.ComparisonEndpointRep

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar _root_.Bost.KK.Group TripleModule


universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "Q" => (1-evenProjection c)
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance endpointProjectionCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance endpointProjectionRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _

set_option backward.isDefEq.respectTransparency false

theorem evenProjection_mul_grading : P*c.grading=P := by
  change ((1/2:ℝ) • (1+c.grading))*c.grading=_
  rw [smul_mul_assoc,add_mul,one_mul,c.grading_square,add_comm c.grading]
  rfl

theorem otherProjection_mul_grading : Q*c.grading= -Q := by
  have h : c.grading=P+P-1 := by
    change c.grading=((1/2:ℝ) • (1+c.grading))+((1/2:ℝ) • (1+c.grading))-1
    module
  rw [sub_mul,one_mul,evenProjection_mul_grading,h]
  abel

theorem evenProjection_operator_right : c.operator*Q=P*c.operator := by
  rw [mul_sub,mul_one,operator_evenProjection,sub_mul,one_mul,sub_sub_cancel]

end Bost.KK.Factorization
