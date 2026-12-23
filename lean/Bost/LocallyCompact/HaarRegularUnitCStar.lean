module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarRegularUnitK
public import Bost.LocallyCompact.HaarWeightedRegularPair

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact


variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [NormalSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [SFinite μ]
    [InnerRegular μ] (L : ContinuousLength G)

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


section Complex

variable [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A)
    [α.StronglyContinuous] [α.PreservesStar] [BottData ℂ] [NeZero (BottData.d ℂ)]

def haarRegularComplexUnitKEquiv (j : ℤ) :=
  haarRegularUnitKEquiv α μ L (exists_weightedHaarCStar_rightApproximation α μ L) j

end Complex

section Unital

variable {𝕜 : Type} [RCLike 𝕜] [NormedRing A] [NormOneClass A] [NormedSpace 𝕜 A] [NormedSpace ℝ A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [StarRing A] [CStarRing A] [StarModule ℝ A] (α : IsometricAction 𝕜 G A)
    [α.StronglyContinuous] [α.PreservesStar]

theorem exists_weightedHaarUnital_rightApproximation
    (a : WeightedHaarCrossedProduct α μ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : WeightedHaarCrossedProduct α μ L, ‖b‖ ≤ 1 ∧ ‖a * b - a‖ < ε :=
  WeightedHaarCrossedProduct.exists_contractingRightApproximation (Filter.IsApproximateUnit.pure_one A)
    (show ∀ᶠ e in pure (1 : A), ‖e‖ ≤ 1 by simp) a hε

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def haarRegularUnitalKEquiv (j : ℤ) :=
  haarRegularUnitKEquiv α μ L (exists_weightedHaarUnital_rightApproximation μ L α) j

end Unital

end Bost.LocallyCompact
