module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarWeightedInvolution
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Bost.Analytic
open scoped CStarAlgebra ComplexOrder

namespace Bost.LocallyCompact


variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [NormalSpace G]
    [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [SFinite μ] [InnerRegular μ]
    (L : ContinuousLength G)

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


local notation "W" => WeightedHaarCrossedProduct α μ L

theorem exists_weightedHaarCStar_rightApproximation
    (a : W) {ε : ℝ} (hε : 0 < ε) : ∃ b : W, ‖b‖ ≤ 1 ∧ ‖a * b - a‖ < ε := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let h := CStarAlgebra.increasingApproximateUnit A
  exact WeightedHaarCrossedProduct.exists_contractingRightApproximation h.toIsApproximateUnit h.eventually_norm a hε

def weightedHaarRegularCompact :=
  BanachPair.regularCompactComparison ℂ W (exists_weightedHaarCStar_rightApproximation α μ L)

theorem weightedHaarRegularCompact_isometry : Isometry (weightedHaarRegularCompact α μ L) :=
  BanachPair.regularCompactComparison_isometry ℂ W (exists_weightedHaarCStar_rightApproximation α μ L)

theorem weightedHaarRegularCompact_surjective :
    Function.Surjective (weightedHaarRegularCompact α μ L) :=
  BanachPair.regularCompactComparison_surjective ℂ W (exists_weightedHaarCStar_rightApproximation α μ L)

end Bost.LocallyCompact
