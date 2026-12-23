module

public import Bost.Criterion.Gamma.CornerCentralColumn
public import Bost.Criterion.Gamma.CornerZero
public import Bost.Criterion.Gamma.CornerCommute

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

theorem commute_cornerCentral {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y]
    [ProperSMul G Y] (θ : CentralAction D Y) (f : C₀(Y,ℂ)) (r : reducedCarrier μ D) :
    Commute (cornerCentral μ D θ f) (cornerLeft μ D r) := by
  have h : cornerCentral μ D θ f =
      cornerOperator μ D (cornerDiag μ D (Regular.centralRepresentation μ D θ f)) :=
    NonUnitalStarAlgHom.comp_apply _ _ _
  rw [h]
  exact commute_cornerDiag μ D _ _ (Regular.centralRepresentation_commute μ D θ f r)

end Bost.Criterion.Gamma
