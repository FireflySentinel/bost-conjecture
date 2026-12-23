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
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance cycleFactorKernelOperatorCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonKernel_op_eq (x : (W).V) :
    (comparisonKernelSum c hc s).operator.val x=(comparisonKernelZero c hc s).operator.val x := by
  have h₀ : (diagAdj (M) (sumModule (M) (M)) (0,diagAdj (M) (M) (-0,-0))).val x=0 := by
    simp only [neg_zero]
    rfl
  have h₁ := congrArg (fun T : (comparisonKernelZero c hc s).E.hilbert.adjointable => T.val x)
    (comparisonKernelZero_op c hc s)
  exact h₀.trans h₁.symm

end Bost.KK.Factorization
