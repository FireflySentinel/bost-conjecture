module

public import Bost.KK.Descent.Factorization.CycleFactorKernelZero
public import Bost.KK.Descent.Factorization.CycleFactorKernelMorita
public import Bost.KK.Descent.Factorization.EndpointMatrixDiag
public import Bost.KK.Descent.Factorization.CycleAlgebraFull

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar KK.Group Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c) (s : EvenStandard c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance cycleFactorKernelGradeCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonKernel_grade_eq (x : (W).V) :
    (comparisonKernelSum c hc s).grading.val x=(comparisonKernelZero c hc s).grading.val x := by
  change (diagAdj (M) (sumModule (M) (M)) (1,diagAdj (M) (M) (-1,-1))).val x=
    (TripleModule.matrix (M) comparisonGrade).val x
  exact congrArg (fun T : (W).adjointable => T.val x)
    (matrix_diag_value c (1:D) (-1) (-1)).symm

end Bost.KK.Factorization
