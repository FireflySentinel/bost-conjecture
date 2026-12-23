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
theorem cornerCentral_second {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y]
    [ProperSMul G Y] (θ : CentralAction D Y) (f : C₀(Y,ℂ)) (z : essentialHilbert D) :
    cornerCentral μ D θ f (cornerSecond μ D z) = 0 :=
  diagonal_second μ D (Regular.multiplyOp μ D (θ.hom f))
    (map_zero (Regular.multiplyOp μ D (θ.hom f))) _ (cornerDiag_apply μ D _) z

theorem cornerLeft_second (r : reducedCarrier μ D) (z : essentialHilbert D) :
    cornerLeft μ D r (cornerSecond μ D z) = 0 :=
  diagonal_second μ D (Regular.representation μ D r).val
    (Regular.representation μ D r).val.map_zero _ (cornerDiag_apply μ D _) z

end Bost.Criterion.Gamma
