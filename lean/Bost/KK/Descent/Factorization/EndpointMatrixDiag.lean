module

public import Bost.KK.Descent.Factorization.ComparisonEndpointRep

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar _root_.Bost.KK.Group TripleModule

section General
variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B]
  [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  (H : HilbertModule 𝕜 B)

theorem matrix_diag_general (A B C : H.adjointable) :
    matrix H (comparisonRep A B 0 0 C)=diagAdj H (sumModule H H) (A,diagAdj H H (B,C)) := by
  apply matrix_ext
  intro x i
  rw [matrix_apply]
  fin_cases i <;> simp [comparisonRep,Fin.sum_univ_three] <;> rfl

end General

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "Q" => (1-evenProjection c)
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance endpointDiagCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance endpointDiagRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _

set_option backward.isDefEq.respectTransparency false

theorem matrix_diag_value (A B C : D) :
    matrix (M) (comparisonRep A B 0 0 C) = diagAdj (M) (sumModule (M) (M))
      (A,diagAdj (M) (M) (B,C)) := matrix_diag_general (M) A B C

end Bost.KK.Factorization
