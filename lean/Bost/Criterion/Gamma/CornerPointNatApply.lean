module

public import Bost.Criterion.Gamma.CornerPointNat

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External KK.Orbit KK.ScalarIndex Haar Criterion.Haar
  TopSide

universe u v

attribute [local irreducible] HomotopyGroup.commGroup OAI.WeakPureInfiniteness.spatialAmbientCStar

attribute [local irreducible] Bost.Analytic.nonUnitalKComparisonMap

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.TopK.map Bost.Analytic.scalarQuotient Bost.Analytic.NonUnitalK

attribute [-instance] Complex.instNormedField Complex.instDenselyNormedField

attribute [local instance] cornerPointOrder cornerPointStarOrder cornerPointCStar

theorem pointNat {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    [SFinite μ] (B : Obj.{u} ℂ G) (p : HaarCrossedProduct B.alg.action μ) (hp : p * p = p)
    (hps : star p = p) [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    {X X' : Obj.{u} ℂ singletonGroup} (a : X ⟶ X')
    (z : NonUnitalK ℂ (I := X.alg.carrier) 0) :
    pointK.{u,v} μ B p hp hps X' (scalarKMap a z) =
      (reducedLift.{u,v} μ 0).map (tensorMor ((KK.pullback.{u} (𝕜 := ℂ) (1 : G →* singletonGroup)
        continuous_const).map a) B) (pointK.{u,v} μ B p hp hps X z) := by
  have h := ConcreteCategory.congr_hom (pointNatMap_naturality.{u,v} μ B p hp hps a) (ULift.up z)
  simp only [ConcreteCategory.comp_apply] at h
  exact h

end Bost.Criterion.Gamma
