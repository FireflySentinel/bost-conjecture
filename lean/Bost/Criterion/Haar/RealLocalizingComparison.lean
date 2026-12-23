module

public import Bost.Criterion.Haar.ComplexReducedComparison
public import Bost.Criterion.Haar.LocalizingComparison
public import Bost.Criterion.Haar.RealComparisonK
public import Bost.KK.Complexify.Localizing
public import Bost.LocallyCompact.HaarRegularMeasure
public import Bost.BottInst

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open KK LocallyCompact MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

local instance : μ.Regular := haarRegularOfSecondCountable μ

local instance realComparisonTriangulation :
    Pretriangulated (Stable.Stab (KK.suspension : Obj.{max u v} ℝ G ⥤ _)) :=
  (KKCone.coneClass (𝕜 := ℝ) (G := G)).pretriangulated

local instance complexComparisonTriangulation :
    Pretriangulated (Stable.Stab (KK.suspension : Obj.{max u v} ℂ G ⥤ _)) :=
  (KKCone.coneClass (𝕜 := ℂ) (G := G)).pretriangulated

attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap in
theorem complex_comparison_of_CI (X : Obj.{max u v} ℂ G)
    (hX : compactInducedComplexLocalizing.{u,v} (Stable.mk KK.suspension X 0)) (j : ℤ) :
    Function.Bijective (regularReducedComparisonK μ X.alg j) := by
  change Function.Bijective (complexReducedComparisonK μ X j)
  have h := reducedComparison_bijective_of_compactInducedLocalizing.{u,v} μ X hX j
  exact (complexReducedComparisonK_bijective_iff μ X j).mp h

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap in
theorem real_comparison_of_CI (X : Obj.{max u v} ℝ G)
    (hX : localizingClosure Complexify.compactInducedReal.{u,v} (Stable.mk KK.suspension X 0)) (j : ℤ) :
    Function.Bijective (regularReducedComparisonK μ X.alg j) := by
  have h₂ := realReducedComparisonK_bijective_of_complex μ X (j := j) (h := fun k =>
    reducedComparison_bijective_of_compactInducedLocalizing μ _
      (Complexify.map_localizing_realCompactInduced.{u,v} X 0 hX) k)
  exact h₂

end Bost.Criterion.Haar
