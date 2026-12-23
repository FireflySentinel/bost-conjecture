module

public import Bost.Criterion.GammaLift.CentralOp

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

local instance centralTendstoTargetCStar : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩
local instance centralTendstoSourceCStar : Fact (IsCStar ℂ X.alg.carrier) := ⟨X.admissible.2.1⟩

section Cycle

variable (c : X.Cycle D) (hc : Uniqueness.IsSA c)
  (hC : ∀ (f : C₀(Y, ℂ)) (a : X.alg.carrier) (x : c.E.hilbert.V),
    c.representation ((θX.hom f).fst a) x =
      (moduleCentral θ c.E.hilbert f).val (c.representation a x))

local instance centralTendstoStrong : c.E.StronglyContinuous := c.continuous_module
local instance centralTendstoSeparable : SeparableSpace c.E.hilbert.V := moduleSeparable c

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem cycleOp_tendsto_first (a : cycleAlgebra c hc) :
    Tendsto (fun f => (cycleOp θX θ c hc hC f a).val.1) (unitFilter Y) (𝓝 a.val.1) :=
  tendsto_subtype_rng.mpr (central_mul_tendsto θX (Matrix2.E X) a.val.1.val a.val.1.property)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem cycleOp_sum (f : C₀(Y, ℂ)) (a : cycleAlgebra c hc) :
    liftMatrix c (matrixOp θX f a.val.1) +
      moduleCentral θ c.E.hilbert f * (a.val.2 - liftMatrix c a.val.1) =
        (cycleOp θX θ c hc hC f a).val.2 := by
  change _ = moduleCentral θ c.E.hilbert f * a.val.2
  rw [liftMatrix_central θX θ c hC, ← mul_add, add_sub_cancel]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem cycleOp_tendsto_snd (a : cycleAlgebra c hc) :
    Tendsto (fun f => (cycleOp θX θ c hc hC f a).val.2) (unitFilter Y) (𝓝 a.val.2) := by
  refine tendsto_subtype_rng.mpr ?_
  have h1 : Tendsto (fun f => (liftMatrix c (matrixOp θX f a.val.1)).val) (unitFilter Y)
      (𝓝 (liftMatrix c a.val.1).val) :=
    (continuous_subtype_val.tendsto _).comp (((liftMatrix c).continuous.tendsto _).comp
      (cycleOp_tendsto_first θX θ c hc hC a))
  have h2 := moduleCentral_comp_tendsto θ c.E _ ((cycleAlgebra_mem c hc _).mp a.property)
  have h3 := h1.add h2
  have he : (liftMatrix c a.val.1).val + (a.val.2 - liftMatrix c a.val.1).val = a.val.2.val :=
    congrArg Subtype.val (add_sub_cancel (liftMatrix c a.val.1) a.val.2)
  rw [he] at h3
  exact h3.congr fun f => congrArg Subtype.val (cycleOp_sum θX θ c hc hC f a)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem cycleOp_tendsto (a : cycleAlgebra c hc) :
    Tendsto (fun f => cycleOp θX θ c hc hC f a) (unitFilter Y) (𝓝 a) :=
  tendsto_subtype_rng.mpr ((cycleOp_tendsto_first θX θ c hc hC a).prodMk_nhds
    (cycleOp_tendsto_snd θX θ c hc hC a))

end Cycle

end Bost.Criterion.GammaLift
