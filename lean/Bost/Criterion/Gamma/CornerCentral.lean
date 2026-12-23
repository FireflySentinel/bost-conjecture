module

public import Bost.Criterion.Gamma.CornerIntertwine
public import Bost.Criterion.Gamma.CornerOperators
public import Bost.Criterion.Gamma.CentralCommute

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

def cornerCentral {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G Y]
    (θ : CentralAction D Y) : C₀(Y,ℂ) →⋆ₙₐ[ℂ] (cornerHilbert μ D →L[ℂ] cornerHilbert μ D) :=
  (cornerOperator μ D).comp ((cornerDiag μ D).comp (Regular.centralRepresentation μ D θ))

end Bost.Criterion.Gamma
