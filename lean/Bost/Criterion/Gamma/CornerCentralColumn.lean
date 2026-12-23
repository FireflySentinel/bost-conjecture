module

public import Bost.Criterion.Gamma.CornerCentral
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

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem cornerCentral_column {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y]
    [ProperSMul G Y] (θ : CentralAction D Y) (f : C₀(Y,ℂ)) (ζ : Lp D.alg.carrier 2 μ)
    (η : essentialHilbert D) :
    cornerCentral μ D θ f (cornerFirst μ D (columnValue μ D η ζ)) =
      cornerFirst μ D (columnValue μ D η (Regular.multiply μ D (θ.hom f) ζ)) :=
  diagonal_first μ D (Regular.multiplyOp μ D (θ.hom f)) _ (cornerDiag_apply μ D _) _ _ _
    (Regular.multiplyOp_columnIn μ D (θ.hom f) ζ)

end Bost.Criterion.Gamma
