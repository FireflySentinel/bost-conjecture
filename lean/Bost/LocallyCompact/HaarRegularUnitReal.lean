module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarRegularUnitK
public import Bost.LocallyCompact.HaarWeightedInvolution
public import Bost.LocallyCompact.RealContractiveApproximateUnit

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact


variable {G A H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [NormalSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarRing A] [CStarRing A] [StarModule ℝ A]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (α : IsometricAction ℝ G A) [α.StronglyContinuous] [α.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [SFinite μ] [InnerRegular μ] (L : ContinuousLength G)
    (ρ : A →⋆ₙₐ[ℝ] (H →L[ℝ] H)) (hρ : Isometry ρ)

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


include hρ in
theorem exists_weightedHaarRepresentedReal_rightApproximation
    (a : WeightedHaarCrossedProduct α μ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : WeightedHaarCrossedProduct α μ L, ‖b‖ ≤ 1 ∧ ‖a * b - a‖ < ε := by
  obtain ⟨_, h, hn⟩ := exists_realApproximateUnit_of_isometricRepresentation ρ hρ
  exact WeightedHaarCrossedProduct.exists_contractingRightApproximation h hn a hε

variable [BottData ℝ] [NeZero (BottData.d ℝ)]

def haarRegularRepresentedRealUnitKEquiv (j : ℤ) :=
  haarRegularUnitKEquiv α μ L
    (exists_weightedHaarRepresentedReal_rightApproximation α μ L ρ hρ) j

end Bost.LocallyCompact
