module

public import Bost.Criterion.GammaLift.CentralCorner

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

local instance centralKerTargetCStar : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩
local instance centralKerSourceCStar : Fact (IsCStar ℂ X.alg.carrier) := ⟨X.admissible.2.1⟩

section Cycle

variable (c : X.Cycle D) (hc : Uniqueness.IsSA c)
  (hC : ∀ (f : C₀(Y, ℂ)) (a : X.alg.carrier) (x : c.E.hilbert.V),
    c.representation ((θX.hom f).fst a) x =
      (moduleCentral θ c.E.hilbert f).val (c.representation a x))

local instance centralKerStrong : c.E.StronglyContinuous := c.continuous_module
local instance centralKerSeparable : SeparableSpace c.E.hilbert.V := moduleSeparable c

variable (s : EvenStandard c)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem compact_central (f : C₀(Y, ℂ))
    (z : (Kernel.obj (cycleCornerQuotient c hc)).alg.carrier) :
    (cycleKernelCompact c hc s).toHom (((kernelCentral θX θ c hc hC).hom f).fst z) =
      ((compactCentral θ c.E).hom f).fst ((cycleKernelCompact c hc s).toHom z) := by
  refine Subtype.ext ?_
  change (((kernelCentral θX θ c hc hC).hom f).fst z).val.val.val.2 =
    moduleCentral θ c.E.hilbert f * z.val.val.val.2
  rw [kernelCentral_val, cornerCentral_val]
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem create_central (f : C₀(Y, ℂ)) (b : D.alg.carrier) :
    (moduleCentral θ c.E.hilbert f).val (s.create b) = s.create ((θ.hom f).fst b) := by
  let : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
  let : StarOrderedRing D.alg.carrier := CStarAlgebra.spectralOrderedRing _
  have h := CStarAlgebra.increasingApproximateUnit D.alg.carrier
  have : (CStarAlgebra.approximateUnit D.alg.carrier).NeBot := h.neBot
  have he (e : D.alg.carrier) : (moduleCentral θ c.E.hilbert f).val (s.create (b * e)) =
      s.create ((θ.hom f).fst (b * e)) := by
    have h1 : s.create (b * e) = c.E.hilbert.right e (s.create b) :=
      (s.cornerData.create_right e b).symm
    have h2 : c.E.hilbert.right ((θ.hom f).fst e) (s.create b) =
        s.create (b * (θ.hom f).fst e) := s.cornerData.create_right _ b
    rw [h1, moduleCentral_right, h2, multiplier_assoc _ (θ.central f)]
  have h1 := ((((moduleCentral θ c.E.hilbert f).val.comp s.create).continuous.tendsto b).comp
    (h.tendsto_mul_left b))
  have h2 := ((s.create.continuous.comp (θ.hom f).fst.continuous).tendsto b).comp
    (h.tendsto_mul_left b)
  exact tendsto_nhds_unique (h1.congr fun e => he e) h2

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem corner_central (f : C₀(Y, ℂ)) (b : D.alg.carrier) :
    s.cornerData.corner.toHom ((θ.hom f).fst b) =
      ((compactCentral θ c.E).hom f).fst (s.cornerData.corner.toHom b) := by
  refine Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun x => ?_))
  change s.create ((θ.hom f).fst b * s.annihilate x) =
    (moduleCentral θ c.E.hilbert f).val (s.create (b * s.annihilate x))
  rw [create_central θ c s, multiplier_assoc']

end Cycle

end Bost.Criterion.GammaLift
