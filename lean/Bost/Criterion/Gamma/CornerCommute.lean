module

public import Bost.Criterion.Gamma.CornerSpace
public import Bost.Criterion.Gamma.CornerDiag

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
theorem commute_cornerDiag (S T : (Regular.coeffModule μ D).adjointable) (h : S * T = T * S) :
    cornerOperator μ D (cornerDiag μ D S) * cornerOperator μ D (cornerDiag μ D T) =
      cornerOperator μ D (cornerDiag μ D T) * cornerOperator μ D (cornerDiag μ D S) := by
  rw [← map_mul (cornerOperator μ D), ← map_mul (cornerOperator μ D), ← map_mul (cornerDiag μ D),
    ← map_mul (cornerDiag μ D), h]

end Bost.Criterion.Gamma
