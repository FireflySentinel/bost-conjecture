module

public import Bost.Criterion.Gamma.Crossed

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK KK.RealCStar Haar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)

local notation "B" => D.alg.carrier
local notation "H" => faithfulCoefficientHilbert D.alg.carrier
local notation "ρ" => faithfulCoefficientRepresentation D.alg.carrier
local notation "L2" => Lp D.alg.carrier 2 μ

local instance comparisonCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

theorem val_comparison (f : HaarCrossedProduct D.alg.action μ) :
    (universalRegularHaarComparison D.alg.action μ f).val =
      (regularPair μ D).integratedHaar μ (show Lp B 1 μ from f) := by
  unfold universalRegularHaarComparison regularHaarStarComparison regularHaarComparison
    CovariantRepresentation.integratedHaarAlgHom regularPair
  rfl

end Bost.Criterion.Gamma.Regular
