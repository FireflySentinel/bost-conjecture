module

public import Bost.KK.Descent.Factorization.ComparisonZeroComm
public import Bost.KK.Descent.Factorization.ComparisonZeroSquare
public import Bost.KK.Descent.Factorization.ComparisonZeroDefect
public import Bost.KK.Descent.Factorization.CycleAlgebraDiagonal
public import Bost.KK.Descent.Factorization.ComparisonPerturbation
public import Bost.KK.Unit
public import Bost.Criterion.Universal.Morita

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar KK.Group
open TripleModule

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "Q" => (1-evenProjection c)
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance comparisonZeroDegenerateCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency true

private theorem selfAdjoint_defect_mul_zero {R : Type*} [Ring R] [StarRing R]
    (u v : R) (h : star u=u) : (u-star u)*v=0 := by rw [h,sub_self,zero_mul]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonZero_degenerate : (comparisonDiagCycle c hc 0).toKasparovCycle.Degenerate := by
  refine ⟨fun a => ?_,fun a => ?_,fun a => ?_,fun g a => ?_⟩
  · exact congrArg (fun T : (W).adjointable => T.val) (comparisonZero_comm c hc a)
  · exact congrArg (fun T : (W).adjointable => T.val) (comparisonZero_square c hc a)
  · have h : (comparisonOp c-star (comparisonOp c))*comparisonAdjRep c hc ((cycleDiag c hc 0).toHom a)=0 := by
      exact selfAdjoint_defect_mul_zero (comparisonOp c) (comparisonAdjRep c hc ((cycleDiag c hc 0).toHom a))
        (comparisonOp_star c)
    exact congrArg (fun T : (W).adjointable => T.val) h
  · exact congrArg (fun T : (W).adjointable => T.val) (comparisonZero_defect c hc a g)

end Bost.KK.Factorization
