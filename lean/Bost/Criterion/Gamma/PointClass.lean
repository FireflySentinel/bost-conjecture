module

public import Bost.Criterion.Haar.Assembly
public import Bost.Criterion.Haar.ReducedLift
public import Bost.Criterion.Haar.ReducedComparison
public import Bost.TopSide.Statement

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.TopK.map Bost.Analytic.scalarQuotient

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Gamma

open KK Analytic Statement LocallyCompact TopSide Criterion.Haar

universe u v w

theorem kFunctor_map_kIn_idempotent [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    {B C : BanachAlgebraObject.{w} ℂ} {D : Type w} [NonUnitalNormedRing D] [NormedSpace ℂ D]
    [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] (a : D →ₙₐ[ℂ] B.A) (ha : Continuous a)
    (g : B ⟶ C) (p : D) (hp : p * p = p) (q : C.A) (hq : q * q = q) (h : g.hom (a p) = q) :
    ((BanachAlgebraObject.kFunctor 0).map g).hom (kIn a ha (idealIdempotentKZero (𝕜 := ℂ) p hp)) =
      idealIdempotentKZero (𝕜 := ℂ) q hq := by
  have h₁ : a p * a p = a p := by rw [← map_mul, hp]
  exact (congrArg ((BanachAlgebraObject.kFunctor 0).map g).hom
    (map_idealIdempotentKZero_eq a ha p hp (a p) h₁ rfl)).trans
    (map_idealIdempotentKZero_eq g.hom g.continuous (a p) h₁ q hq h)

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [BottData ℂ] [NeZero (BottData.d ℂ)]
  [NeZero (BottData.c ℂ)]

omit [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] in
theorem reducedComparison_hom_universal (X : Obj.{u} ℂ G) (a : GAlgebra.Crossed μ X.alg) :
    (reducedComparison.{u,v} μ X).hom a = universalRegularHaarComparison X.alg.action μ a := by
  obtain ⟨A, hA⟩ : ∃ A, canonicalObj A = X := ⟨X, canonicalObj_eq X⟩
  revert a
  rw [← hA]
  intro a
  rw [reducedComparison_canonical]
  rfl

theorem heq_hom_eqToHom_kIn_idempotent
    {B C : BanachAlgebraObject.{w} ℂ} {Z W : AddCommGrpCat.{w}}
    (hZ : Z = (BanachAlgebraObject.kFunctor 0).obj B)
    (hW : W = (BanachAlgebraObject.kFunctor 0).obj C) (m : Z ⟶ W) (g : B ⟶ C)
    (hm : HEq m ((BanachAlgebraObject.kFunctor 0).map g))
    {D : Type w} [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
    [SMulCommClass ℂ D D] (a : D →ₙₐ[ℂ] B.A) (ha : Continuous a)
    (p : D) (hp : p * p = p) (q : C.A) (hq : q * q = q) (h : g.hom (a p) = q) :
    HEq (m.hom ((eqToHom hZ.symm).hom (kIn a ha (idealIdempotentKZero (𝕜 := ℂ) p hp))))
      (idealIdempotentKZero (𝕜 := ℂ) q hq) := by
  subst hZ hW
  cases hm
  exact heq_of_eq (kFunctor_map_kIn_idempotent a ha g p hp q hq h)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem heq_reducedComparisonNat_app (X : Obj.{u} ℂ G) :
    HEq ((reducedComparisonNat.{u,v} μ 0).app X)
      ((BanachAlgebraObject.kFunctor.{max u v} 0).map (reducedComparison.{u,v} μ X)) :=
  HEq.rfl

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem reducedLift_obj_eq (X : Obj.{u} ℂ G) :
    (reducedLift.{u,v} μ 0).obj X =
      (BanachAlgebraObject.kFunctor.{max u v} 0).obj (reducedAlgebra.{u,v} μ X) :=
  rfl

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK in
theorem reducedComparisonNat_liftPoint (A : GAlgebra.{u} ℂ G) [A.action.StronglyContinuous]
    [A.action.PreservesStar] (hA : A.Admissible) (a : GAlgebra.Crossed μ A)
    (ha : a * a = a) (b : UniversalReducedHaarCrossedProduct A.action μ) (hb : b * b = b)
    (h : universalRegularHaarComparison A.action μ a = b) :
    (reducedComparisonNat.{u,v} μ 0).app (Obj.mk A hA)
        (liftPoint.{u,v} μ A hA (Obj.mk A hA) (lift_obj_eq.{u,v} μ 0 _) (idealIdempotentKZero (𝕜 := ℂ) a ha)) =
      (idealIdempotentKZero (𝕜 := ℂ) b hb : (reducedLift.{u,v} μ 0).obj (Obj.mk A hA)) :=
  by
  have k := heq_hom_eqToHom_kIn_idempotent (B := algebra.{u,v} μ (Obj.mk A hA))
    (C := reducedAlgebra.{u,v} μ (Obj.mk A hA)) (lift_obj_eq.{u,v} μ 0 (Obj.mk A hA))
    (reducedLift_obj_eq.{u,v} μ (Obj.mk A hA)) ((reducedComparisonNat.{u,v} μ 0).app (Obj.mk A hA))
    (reducedComparison.{u,v} μ (Obj.mk A hA)) (heq_reducedComparisonNat_app.{u,v} μ (Obj.mk A hA))
    (fromCrossed.{u,v} μ A hA) (continuous_fromCrossed.{u,v} μ A hA) a ha b hb
    ((reducedComparison_hom_universal.{u,v} μ (Obj.mk A hA) a).trans h)
  exact eq_of_heq k

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK in
theorem reducedLift_map_idempotent {X Y : Obj.{u} ℂ G} (f : EquivHom X Y)
    (a : UniversalReducedHaarCrossedProduct X.alg.action μ) (ha : a * a = a)
    (b : UniversalReducedHaarCrossedProduct Y.alg.action μ) (hb : b * b = b)
    (h : reducedCrossed.{u,v} μ f a = b) :
    (reducedLift.{u,v} μ 0).map (ofHom f)
        (idealIdempotentKZero (𝕜 := ℂ) a ha : (reducedLift.{u,v} μ 0).obj X) =
      (idealIdempotentKZero (𝕜 := ℂ) b hb : (reducedLift.{u,v} μ 0).obj Y) := by
  rw [reducedLift_hom]
  have k := map_idealIdempotentKZero_eq (𝕜 := ℂ)
    (A := UniversalReducedHaarCrossedProduct X.alg.action μ)
    (D := UniversalReducedHaarCrossedProduct Y.alg.action μ) (reducedCrossed.{u,v} μ f)
    (continuous_reducedCrossed.{u,v} μ f) a ha b hb h
  exact k

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK in
omit [μ.InnerRegular] in
theorem point_eq_liftPoint (Y : CocompactSubspace G S) (c : Cutoff μ Y) :
    point.{u,v} μ ℂ Y = liftPoint.{u,v} μ (functionAlgebra ℂ Y) (spaceObj.{u,v} ℂ Y).admissible
      (spaceObj.{u,v} ℂ Y) (lift_obj_eq.{u,v} μ 0 _)
      (idealIdempotentKZero (𝕜 := ℂ) (c.projection ℂ (-1/2))
        (c.projection_idempotent ℂ (-1/2))) :=
  congrArg (liftPoint.{u,v} μ (functionAlgebra ℂ Y) (spaceObj.{u,v} ℂ Y).admissible
    (spaceObj.{u,v} ℂ Y) (lift_obj_eq.{u,v} μ 0 _))
    (cutoff_eq μ (c.projection ℂ (-1/2)) (c.isCutoffProjection μ Y))

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK in
theorem reducedComparison_point (Y : CocompactSubspace G S) (c : Cutoff μ Y)
    (b : UniversalReducedHaarCrossedProduct (spaceObj.{u,v} ℂ Y).alg.action μ) (hb : b * b = b)
    (h : universalRegularHaarComparison (spaceObj.{u,v} ℂ Y).alg.action μ
      (c.projection ℂ (-1/2)) = b) :
    (reducedComparisonNat.{u,v} μ 0).app (spaceObj ℂ Y) (point.{u,v} μ ℂ Y) =
      (idealIdempotentKZero (𝕜 := ℂ) b hb : (reducedLift.{u,v} μ 0).obj (spaceObj.{u,v} ℂ Y)) :=
  (congrArg ((reducedComparisonNat.{u,v} μ 0).app (spaceObj ℂ Y)) (point_eq_liftPoint.{u,v} μ Y c)).trans
    (reducedComparisonNat_liftPoint.{u,v} μ (functionAlgebra ℂ Y) (spaceObj.{u,v} ℂ Y).admissible
      (c.projection ℂ (-1/2)) (c.projection_idempotent ℂ (-1/2)) b hb h)

end Bost.Criterion.Gamma
