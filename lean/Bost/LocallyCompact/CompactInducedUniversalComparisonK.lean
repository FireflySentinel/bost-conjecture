module

public import Bost.LocallyCompact.CompactInducedHaarLifts
public import Bost.LocallyCompact.UniversalReducedComparisonK

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

open MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact

attribute [local instance] compactInducedUniversalCStar
attribute [local instance] compactInducedSourceRing compactInducedSourceSpace compactInducedSourceAction
attribute [local instance] compactInducedTargetRing compactInducedTargetSpace compactInducedTargetAdd
  compactInducedTargetAction compactInducedTargetSemiring compactInducedTargetMul compactInducedTargetScalar
  compactInducedTargetTower compactInducedTargetComm

variable {G A : Type*} [NonUnitalCStarAlgebra A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {K : Subgroup G} (β : IsometricAction ℂ K A) [β.PreservesStar]
    [T2Space (G ⧸ K)] [LocallyCompactSpace (G ⧸ K)]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

local notation "α" => compactInducedCoefficientAction β
local notation "R" => UniversalReducedHaarCrossedProduct α μ

local instance compactInducedComparisonComplete : CompleteSpace ↥R :=
  (universalReducedHaarCStarAlgebra α μ).toCompleteSpace

omit [NeZero (BottData.c ℂ)] in
theorem universalRegularHaarComparisonK_compactInduced_bijective
    (hK : IsCompact (K : Set G)) (j : ℤ) :
    Function.Bijective (universalRegularHaarComparisonK (α) μ j) := by
  let D := universalRegularCompactInducedComparisonData β μ hK
  exact D.nonUnitalK_bijective j

end Bost.LocallyCompact
