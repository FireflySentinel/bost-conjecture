module

public import Bost.KK.Descent.Factorization.EndpointCorrectionCompact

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

local instance endpointCorrectionCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance endpointCorrectionRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _

set_option backward.isDefEq.respectTransparency false

def comparisonOneCorrected : X.Cycle Y :=
  localPerturbationCycle (comparisonDiagCycle c hc 1) (comparisonOneCorrection c)
    (comparisonOneCorrection_odd c hc) (comparisonOneCorrection_left c hc) (comparisonOneCorrection_right c hc)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonOneCorrected_op : (comparisonOneCorrected c hc).operator =
    matrix (M) (comparisonOperator 0 (c.operator*Q)) := by
  change matrix (M) (comparisonOperator P (c.operator*Q))+ -(matrix (M) (comparisonOperator P 0))=_
  rw [← sub_eq_add_neg,← matrix_sub]
  congr 1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [comparisonOperator,Matrix.sub_apply]

end Bost.KK.Factorization
