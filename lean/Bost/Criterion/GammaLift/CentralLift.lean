module

public import Bost.Criterion.GammaLift.CentralMatrix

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

local instance centralCycTargetCStar : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩
local instance centralCycSourceCStar : Fact (IsCStar ℂ X.alg.carrier) := ⟨X.admissible.2.1⟩

section Cycle

variable (c : X.Cycle D) (hc : Uniqueness.IsSA c)
  (hC : ∀ (f : C₀(Y, ℂ)) (a : X.alg.carrier) (x : c.E.hilbert.V),
    c.representation ((θX.hom f).fst a) x =
      (moduleCentral θ c.E.hilbert f).val (c.representation a x))

local instance centralCycStrong : c.E.StronglyContinuous := c.continuous_module
local instance centralCycSeparable : SeparableSpace c.E.hilbert.V := moduleSeparable c

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
include hC in
theorem liftMatrix_central (f : C₀(Y, ℂ)) (T : compact (Matrix2.E X)) :
    liftMatrix c (matrixOp θX f T) =
      moduleCentral θ c.E.hilbert f * liftMatrix c T := by
  have hr (a : X.alg.carrier) : repHom c ((θX.hom f).fst a) =
      moduleCentral θ c.E.hilbert f * repHom c a :=
    Subtype.ext (ContinuousLinearMap.ext (hC f a))
  rw [liftMatrix_apply, liftMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [liftedEntry_apply, liftedEntry_apply, entry_matrixOp, hr, ← mul_assoc,
    ← moduleCentral_commute, mul_assoc, mul_assoc, mul_assoc]

end Cycle

end Bost.Criterion.GammaLift
