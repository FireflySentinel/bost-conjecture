module

public import Bost.Criterion.Gamma.CornerPointFunctor
public import Bost.Criterion.Haar.ReducedLift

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

theorem pointK_scalarGenerator {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    [SFinite μ] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    (B : Obj.{u} ℂ G) (p : HaarCrossedProduct B.alg.action μ) (hp : p * p = p)
    (hps : star p = p) :
    pointK.{u,v} μ B p hp hps (scalarObj.{u,0} ℂ singletonGroup) (scalarGenerator (𝕜 := ℂ)) =
      nonUnitalKComparisonMap
        (pointHom.{u,v} μ B p hp hps (scalarObj.{u,0} ℂ singletonGroup)).toNonUnitalAlgHom
        (continuous_nonUnitalCStarHom _) 0
        (idealIdempotentKZero (𝕜 := ℂ) (scalarUnit (𝕜 := ℂ)) scalarUnit_sq) := rfl

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.Analytic.nonUnitalKComparisonMap Bost.TopK.map
  Bost.Analytic.scalarQuotient Bost.Analytic.NonUnitalK
  Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

theorem nonUnitalK_idempotent_eq [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    {A C E : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra E]
    (f : A →ₙₐ[ℂ] C) (g : E →ₙₐ[ℂ] C) (hf : Continuous f) (hg : Continuous g) (q : A)
    (hq : q * q = q) (e : E) (he : e * e = e) (h : f q = g e) :
    nonUnitalKComparisonMap f hf 0 (idealIdempotentKZero (𝕜 := ℂ) q hq) =
      nonUnitalKComparisonMap g hg 0 (idealIdempotentKZero (𝕜 := ℂ) e he) := by
  have hge : g e * g e = g e := (map_mul g e e).symm.trans (congrArg g he)
  exact (map_idealIdempotentKZero_eq f hf q hq (g e) hge h).trans
    (map_idealIdempotentKZero_eq g hg e he (g e) hge rfl).symm

theorem reducedLift_ofHom_apply {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    [SFinite μ] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    {X Y : Obj.{u} ℂ G} (f : EquivHom X Y)
    (x : NonUnitalK ℂ (I := reducedCarrier μ X) 0) :
    (reducedLift.{u,v} μ 0).map (ofHom f) x =
      nonUnitalKComparisonMap (reducedCrossed μ f) (continuous_reducedCrossed μ f) 0 x :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (reducedLift_hom μ 0 f)) x

theorem cornerPoint_reducedCrossed {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    [SFinite μ] (B : Obj.{u} ℂ G) (p : HaarCrossedProduct B.alg.action μ) (hp : p * p = p)
    (hps : star p = p) (j : EquivHom B (B.tensor (scalarObj.{u,v} ℂ G)))
    (hj : ∀ b : B.alg.carrier, j.toHom b =
      tensorElement B (scalarObj.{u,v} ℂ G) b (ULift.up (1 : ℂ))) :
    reducedCrossed μ j (universalRegularHaarComparison B.alg.action μ p) =
      (pointHom.{u,v} μ B p hp hps (scalarObj.{u,0} ℂ singletonGroup) (scalarUnit (𝕜 := ℂ)) :
        reducedCarrier μ (B.tensor (scalarObj.{u,v} ℂ G))) := by
  refine (universalReducedHaarMap_apply μ j.toHom j.equivariant p).trans ?_
  refine congrArg (universalRegularHaarComparison _ μ) (HaarCrossedProduct.ext ?_)
  filter_upwards [productElement_ae μ B (scalarObj.{u,v} ℂ G) p (ULift.up (1 : ℂ)),
    HaarCrossedProduct.coe_mapCoefficients (μ := μ) (α := B.alg.action)
      (β := (B.tensor (scalarObj.{u,v} ℂ G)).alg.action) j.toHom.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom j.toHom) j.equivariant p] with x h₁ h₂
  exact h₂.trans ((hj (p x)).trans h₁.symm)

theorem cornerPoint_unit {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    [SFinite μ] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    (B : Obj.{u} ℂ G) (p : HaarCrossedProduct B.alg.action μ) (hp : p * p = p)
    (hps : star p = p) (j : EquivHom B (B.tensor (scalarObj.{u,v} ℂ G)))
    (hj : ∀ b : B.alg.carrier, j.toHom b =
      tensorElement B (scalarObj.{u,v} ℂ G) b (ULift.up (1 : ℂ)))
    (q : reducedCarrier μ B) (hq : q * q = q)
    (hqp : q = universalRegularHaarComparison B.alg.action μ p) :
    (reducedLift.{u,v} μ 0).map (ofHom j)
        (idealIdempotentKZero (𝕜 := ℂ) q hq : (reducedLift.{u,v} μ 0).obj B) =
      pointK.{u,v} μ B p hp hps (scalarObj.{u,0} ℂ singletonGroup) (scalarGenerator (𝕜 := ℂ)) := by
  have hjq : reducedCrossed μ j q =
      (pointHom.{u,v} μ B p hp hps (scalarObj.{u,0} ℂ singletonGroup) (scalarUnit (𝕜 := ℂ)) :
        reducedCarrier μ (B.tensor (scalarObj.{u,v} ℂ G))) :=
    (congrArg (reducedCrossed μ j) hqp).trans (cornerPoint_reducedCrossed μ B p hp hps j hj)
  exact (reducedLift_ofHom_apply μ j (idealIdempotentKZero (𝕜 := ℂ) q hq)).trans
    ((nonUnitalK_idempotent_eq (reducedCrossed μ j)
      (pointHom.{u,v} μ B p hp hps (scalarObj.{u,0} ℂ singletonGroup)).toNonUnitalAlgHom
      (continuous_reducedCrossed μ j) (continuous_nonUnitalCStarHom _) q hq
      (scalarUnit (𝕜 := ℂ)) scalarUnit_sq hjq).trans
      (pointK_scalarGenerator μ B p hp hps).symm)

end Bost.Criterion.Gamma
