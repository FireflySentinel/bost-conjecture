module

public import Bost.Criterion.Gamma.CornerPointAltNat
public import Bost.Criterion.Gamma.CornerPointAltUnit

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External KK.Orbit KK.ScalarIndex Haar Criterion.Haar
  TopSide

universe u v

attribute [local irreducible] HomotopyGroup.commGroup OAI.WeakPureInfiniteness.spatialAmbientCStar

attribute [-instance] Complex.instNormedField Complex.instDenselyNormedField

attribute [local instance] cornerPointOrder cornerPointStarOrder cornerPointCStar

attribute [local irreducible] Bost.Analytic.nonUnitalKComparisonMap

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.TopK.map Bost.Analytic.scalarQuotient Bost.Analytic.NonUnitalK

theorem map_point_class_of {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    [SFinite μ] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    (B : Obj.{u} ℂ G) (p : HaarCrossedProduct B.alg.action μ) (hp : p * p = p)
    (hps : star p = p) (q : reducedCarrier μ B) (hq : q * q = q)
    (hqp : q = universalRegularHaarComparison B.alg.action μ p)
    (x : (reducedLift.{u,v} μ 0).obj B)
    (hx : x = (idealIdempotentKZero (𝕜 := ℂ) q hq : (reducedLift.{u,v} μ 0).obj B))
    (w : EquivHom Obj.unit (scalarObj.{u,v} ℂ G))
    (hw : w.toHom (ULift.up (1 : ℂ)) = ULift.up (1 : ℂ))
    (Z : Obj.{u} ℂ singletonGroup) (a : scalarObj.{u,0} ℂ singletonGroup ⟶ Z) :
    (reducedLift.{u,v} μ 0).map ((rightUnit B).inv ≫
        tensorMor (ofHom w ≫ (KK.pullback (𝕜 := ℂ) (1 : G →* singletonGroup)
          continuous_const).map a) B) x =
      pointK.{u,v} μ B p hp hps Z (omega Z a) := by
  let j : EquivHom B (B.tensor (scalarObj.{u,v} ℂ G)) :=
    (Obj.unitTensorIn B).comp ((Obj.tensorRightHom B w).comp (tensorFlipHom _ B))
  have hunit : (reducedLift.{u,v} μ 0).map (ofHom j) x =
      pointK.{u,v} μ B p hp hps (scalarObj.{u,0} ℂ singletonGroup) (scalarGenerator (𝕜 := ℂ)) := by
    rw [hx]
    exact unitInsert_class.{u,v} μ B p hp hps j (unitInsert_apply.{u,v} B w hw) q hq hqp
  have hsplit : (rightUnit B).inv ≫ tensorMor (ofHom w ≫ (KK.pullback (𝕜 := ℂ)
        (1 : G →* singletonGroup) continuous_const).map a) B =
      ofHom j ≫ tensorMor ((KK.pullback (𝕜 := ℂ) (1 : G →* singletonGroup)
        continuous_const).map a) B := by
    erw [← tensorMor_comp, ← Category.assoc, rightUnit_inv_tensorMor]
    rfl
  rw [hsplit, (reducedLift.{u,v} μ 0).map_comp]
  exact (congrArg _ hunit).trans
    (pointNat.{u,v} μ B p hp hps a (scalarGenerator (𝕜 := ℂ))).symm

end Bost.Criterion.Gamma
