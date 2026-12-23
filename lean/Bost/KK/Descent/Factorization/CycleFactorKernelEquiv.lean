module

public import Bost.KK.Descent.Factorization.CycleFactorKernelGrade
public import Bost.KK.Descent.Factorization.CycleFactorKernelOperator
public import Bost.KK.Descent.Factorization.CycleFactorKernelRepresentation

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar KK.Group Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c) (s : EvenStandard c)

local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance cycleFactorKernelEquivCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

def comparisonKernelEquiv :
    CycleEquiv (comparisonKernelSum c hc s).toKasparovCycle (comparisonKernelZero c hc s).toKasparovCycle where
  map := ContinuousLinearEquiv.refl 𝕜 (W).V
  right _ _ := rfl
  inner _ _ := rfl
  action _ _ := rfl
  grading := comparisonKernel_grade_eq c hc s
  representation := comparisonKernel_rep_eq c hc s
  operator := comparisonKernel_op_eq c hc s

end Bost.KK.Factorization
