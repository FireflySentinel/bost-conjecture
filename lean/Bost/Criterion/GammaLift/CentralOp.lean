module

public import Bost.Criterion.GammaLift.CentralLift

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK KK.Factorization Analytic Statement Criterion.Gamma Criterion.Universal

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X D : Obj.{u} ℂ G} {Y : Type w} [TopologicalSpace Y] [MulAction G Y]
  (θX : CentralAction X Y) (θ : CentralAction D Y)

local instance centralOpTargetCStar : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩
local instance centralOpSourceCStar : Fact (IsCStar ℂ X.alg.carrier) := ⟨X.admissible.2.1⟩

section Cycle

variable (c : X.Cycle D) (hc : Uniqueness.IsSA c)
  (hC : ∀ (f : C₀(Y, ℂ)) (a : X.alg.carrier) (x : c.E.hilbert.V),
    c.representation ((θX.hom f).fst a) x =
      (moduleCentral θ c.E.hilbert f).val (c.representation a x))

local instance centralOpStrong : c.E.StronglyContinuous := c.continuous_module
local instance centralOpSeparable : SeparableSpace c.E.hilbert.V := moduleSeparable c

def cycleOp (f : C₀(Y, ℂ)) (z : cycleAlgebra c hc) : cycleAlgebra c hc :=
  ⟨(matrixOp θX f z.val.1, moduleCentral θ c.E.hilbert f * z.val.2), by
    refine (cycleAlgebra_mem c hc _).mpr ?_
    change (moduleCentral θ c.E.hilbert f * z.val.2 -
      liftMatrix c (matrixOp θX f z.val.1)).val ∈ c.E.hilbert.compactOperators
    rw [liftMatrix_central θX θ c hC, ← mul_sub]
    exact c.E.hilbert.adjointable_mul_mem_compact _ ((cycleAlgebra_mem c hc _).mp z.property)⟩

end Cycle

end Bost.Criterion.GammaLift
