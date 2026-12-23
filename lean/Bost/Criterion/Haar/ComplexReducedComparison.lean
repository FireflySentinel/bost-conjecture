module

public import Bost.Criterion.Haar.ComplexReducedModelK

@[expose] public noncomputable section

attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

open MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic KK LocallyCompact Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)]

theorem toReducedK_bijective_of_eq {C D : GAlgebra.{u} ℂ G} (h : C = D)
    {_hs : C.action.StronglyContinuous} {_hp : C.action.PreservesStar}
    [D.action.StronglyContinuous] [D.action.PreservesStar] (j : ℤ) {p : Prop}
    (e : p ↔ Function.Bijective (nonUnitalKComparisonMap (toReduced μ C).toNonUnitalAlgHom
      (continuous_toReduced μ C) j)) :
    p ↔ Function.Bijective (nonUnitalKComparisonMap (toReduced μ D).toNonUnitalAlgHom
      (continuous_toReduced μ D) j) := by
  subst h
  exact e

theorem complexReducedComparisonK_bijective_iff (X : Obj.{u} ℂ G) (j : ℤ) :
    Function.Bijective (universalRegularHaarComparisonK X.alg.action μ j) ↔
      Function.Bijective (complexReducedComparisonK μ X j) :=
  toReducedK_bijective_of_eq μ (alg_ofCStar_eq X.alg) j
    (cstarReducedModelK_bijective_iff μ X.alg.action j)

end Bost.Criterion.Haar
