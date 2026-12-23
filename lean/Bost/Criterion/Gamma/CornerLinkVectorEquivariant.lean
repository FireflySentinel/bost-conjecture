module

public import Bost.Criterion.Gamma.CornerLinkVectorGeneric

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap
open scoped ENNReal ZeroAtInfty InnerProductSpace CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.Group KK.External Haar Criterion.Haar

universe u v

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y)

attribute [local instance] cornerLinkOrder cornerLinkStarOrder cornerLinkFact

theorem linkVector_equivariant (g : G) (x : Regular.Space μ D) :
    (linkObj.{u,v} μ D Y θ).alg.action g (linkVector.{u,v} μ D Y θ x) =
      linkVector.{u,v} μ D Y θ (Regular.actCLM μ D g x) := by
  refine Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun z => SumSpace.ext ?_ ?_))
  · change Regular.actCLM μ D g ((Regular.coeffModule μ D).right
        (D.alg.action g⁻¹ (show D.alg.carrier from z.2)) x) =
      (Regular.coeffModule μ D).right (show D.alg.carrier from z.2) (Regular.actCLM μ D g x)
    refine ((Regular.equivariant μ D).act_right g x _).trans ?_
    rw [← D.alg.action.mul_apply, mul_inv_cancel, D.alg.action.one_apply]
    rfl
  · change D.alg.action g 0 = 0
    exact map_zero _

end Bost.Criterion.Gamma
