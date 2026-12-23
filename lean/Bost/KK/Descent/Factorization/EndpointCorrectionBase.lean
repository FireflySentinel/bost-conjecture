module

public import Bost.KK.Descent.Factorization.ComparisonEndpointRep

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar KK.Group TripleModule


universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "Q" => (1-evenProjection c)
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance endpointCorrectionBaseCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance endpointCorrectionBaseRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _

set_option backward.isDefEq.respectTransparency false

private theorem neg_odd {R : Type*} [Ring R] (a b : R) (h : a*b= -(b*a)) :
    a*(-b)= -((-b)*a) := by simp only [mul_neg,neg_mul,h,neg_neg]

def comparisonOneCorrection : (W).adjointable := -matrix (M) (comparisonOperator P 0)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonOneCorrection_odd (_hc : Uniqueness.IsSA c) :
    comparisonGrading c*comparisonOneCorrection c =
      -(comparisonOneCorrection c*comparisonGrading c) := by
  change matrix (M) comparisonGrade*(-matrix (M) (comparisonOperator P 0)) =
    -((-matrix (M) (comparisonOperator P 0))*matrix (M) comparisonGrade)
  let A : Matrix (Fin 3) (Fin 3) D := comparisonGrade
  let B := comparisonOperator P 0
  have h : matrix (M) A*matrix (M) B= -(matrix (M) B*matrix (M) A) :=
    (matrix_mul (M) A B).symm.trans ((congrArg (matrix (M)) (comparisonOperator_odd P 0)).trans
      ((matrix_neg (M) (B*A)).trans (congrArg Neg.neg (matrix_mul (M) B A))))
  change matrix (M) A*(-matrix (M) B)= -((-matrix (M) B)*matrix (M) A)
  exact neg_odd (matrix (M) A) (matrix (M) B) h

end Bost.KK.Factorization
