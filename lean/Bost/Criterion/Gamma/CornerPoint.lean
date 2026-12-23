module

public import Bost.Criterion.Gamma.CornerPointNatApply
public import Bost.Criterion.Gamma.CornerPointUnit
public import Bost.Criterion.Gamma.CornerUnitApply
public import Bost.Criterion.Gamma.PointClass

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

universe w in
theorem cornerPoint_map_split {D : Type*} [Category D] (F : D ⥤ AddCommGrpCat.{w}) {X Y Z : D}
    {m : X ⟶ Z} (f : X ⟶ Y) (g : Y ⟶ Z) (h : m = f ≫ g) (x : F.obj X) (y : F.obj Y)
    (hy : (F.map f) x = y) (z : F.obj Z) (hz : (F.map g) y = z) : (F.map m) x = z := by
  subst h
  rw [F.map_comp]
  exact (congrArg (F.map g) hy).trans hz

theorem map_point_class {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    [SFinite μ] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
    (Y : CocompactSubspace G S) (c : Cutoff μ Y)
    (w : EquivHom Obj.unit (scalarObj.{u,v} ℂ G))
    (hw : w.toHom (ULift.up (1 : ℂ)) = ULift.up (1 : ℂ))
    (Z : Obj.{u} ℂ singletonGroup) (a : scalarObj.{u,0} ℂ singletonGroup ⟶ Z) :
    (reducedLift.{u,v} μ 0).map ((rightUnit (spaceObj.{u,v} ℂ Y)).inv ≫
        tensorMor (ofHom w ≫ (KK.pullback (𝕜 := ℂ) (1 : G →* singletonGroup)
          continuous_const).map a) (spaceObj.{u,v} ℂ Y))
        ((reducedComparisonNat.{u,v} μ 0).app (spaceObj.{u,v} ℂ Y) (point.{u,v} μ ℂ Y)) =
      pointK.{u,v} μ (spaceObj.{u,v} ℂ Y) (c.projection ℂ (-1/2)) (c.projection_idempotent ℂ _)
        (c.projection_selfAdjoint ℂ) Z (omega Z a) := by
  let B : Obj.{u} ℂ G := spaceObj.{u,v} ℂ Y
  let p : HaarCrossedProduct B.alg.action μ := c.projection ℂ (-1/2)
  have hp : p * p = p := c.projection_idempotent ℂ _
  have hps : star p = p := c.projection_selfAdjoint ℂ
  let q : reducedCarrier μ B := universalRegularHaarComparison B.alg.action μ p
  have hq : q * q = q := (map_mul _ p p).symm.trans (congrArg _ hp)
  have hpoint : (reducedComparisonNat.{u,v} μ 0).app B (point.{u,v} μ ℂ Y) =
      (idealIdempotentKZero (𝕜 := ℂ) q hq : (reducedLift.{u,v} μ 0).obj B) :=
    reducedComparison_point μ Y c q hq rfl
  let j : EquivHom B (B.tensor (scalarObj.{u,v} ℂ G)) :=
    (Obj.unitTensorIn B).comp ((Obj.tensorRightHom B w).comp (tensorFlipHom _ B))
  have hunit : (reducedLift.{u,v} μ 0).map (ofHom j)
      ((reducedComparisonNat.{u,v} μ 0).app B (point.{u,v} μ ℂ Y)) =
      pointK.{u,v} μ B p hp hps (scalarObj.{u,0} ℂ singletonGroup) (scalarGenerator (𝕜 := ℂ)) :=
    (congrArg _ hpoint).trans
      (cornerPoint_unit.{u,v} μ B p hp hps j (cornerUnit_apply B w hw) q hq rfl)
  have hsplit : (rightUnit B).inv ≫ tensorMor (ofHom w ≫ (KK.pullback (𝕜 := ℂ)
        (1 : G →* singletonGroup) continuous_const).map a) B =
      ofHom j ≫ tensorMor ((KK.pullback (𝕜 := ℂ) (1 : G →* singletonGroup)
        continuous_const).map a) B := by
    erw [← tensorMor_comp, ← Category.assoc, rightUnit_inv_tensorMor]
    rfl
  exact cornerPoint_map_split (reducedLift.{u,v} μ 0) (ofHom j)
    (tensorMor ((KK.pullback (𝕜 := ℂ) (1 : G →* singletonGroup) continuous_const).map a) B)
    hsplit _ _ hunit _ (pointNat.{u,v} μ B p hp hps a (scalarGenerator (𝕜 := ℂ))).symm

end Bost.Criterion.Gamma
