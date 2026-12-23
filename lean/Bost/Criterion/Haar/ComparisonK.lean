module

public import Bost.Criterion.Haar.ReducedComparison

@[expose] public noncomputable section

attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open KK LocallyCompact Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)]

theorem reducedComparisonStar_bijective_iff (X : Obj.{u} ℂ G) (j : ℤ) :
    Function.Bijective ((reducedComparisonStar μ j).app X) ↔
      Function.Bijective (universalRegularHaarComparisonK X.alg.action μ j) := by
  let P := fun Y : Obj.{u} ℂ G =>
    Function.Bijective ((reducedComparisonStar μ j).app Y) ↔
      Function.Bijective (universalRegularHaarComparisonK Y.alg.action μ j)
  have h : P (canonicalObj X) := by
    let K := BanachAlgebraObject.kFunctor (𝕜 := ℂ) j
    have he := congrArg (fun f : algebra μ (canonicalObj X) ⟶ reducedAlgebra μ (canonicalObj X) =>
      Function.Bijective (K.map f)) (reducedComparison_canonical μ X)
    have hh := Iff.of_eq he
    exact hh
  exact (congrArg P (canonicalObj_eq X)).mp h

end Bost.Criterion.Haar
