module

public import Bost.Criterion.Gamma.CornerIntertwine
public import Bost.Criterion.Gamma.CornerZero

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

theorem cornerLeft_eq (r : reducedCarrier μ D) :
    cornerLeft μ D r = (cornerFirst μ D).comp
      ((cornerRegular μ D r).comp (adjoint (cornerFirst μ D))) := by
  refine ContinuousLinearMap.ext fun w => ?_
  exact (congrArg (cornerLeft μ D r) (corner_complete μ D w)).symm.trans
    (((cornerLeft μ D r).map_add _ _).trans
      ((congrArg₂ (· + ·) (cornerLeft_first μ D r _) (cornerLeft_second μ D r _)).trans
        (add_zero _)))

end Bost.Criterion.Gamma
