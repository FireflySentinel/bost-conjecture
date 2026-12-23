module

public import Bost.Criterion.Gamma.CornerPointNatSource

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External KK.Orbit KK.ScalarIndex Haar Criterion.Haar
  TopSide

universe u v

attribute [local irreducible] HomotopyGroup.commGroup OAI.WeakPureInfiniteness.spatialAmbientCStar

attribute [-instance] Complex.instNormedField Complex.instDenselyNormedField

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.Analytic.nonUnitalKComparisonMap
  Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

attribute [local instance] cornerPointOrder cornerPointStarOrder cornerPointCStar

theorem nonUnitalKComparisonMap_square [BottData ℂ] [NeZero (BottData.d ℂ)] {A A' C C' : Type*}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [NonUnitalNormedRing A'] [NormedSpace ℂ A'] [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A']
    [NonUnitalNormedRing C] [NormedSpace ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C]
    [NonUnitalNormedRing C'] [NormedSpace ℂ C'] [IsScalarTower ℂ C' C'] [SMulCommClass ℂ C' C']
    (f : A →ₙₐ[ℂ] A') (g' : A' →ₙₐ[ℂ] C') (g : A →ₙₐ[ℂ] C) (k : C →ₙₐ[ℂ] C')
    (hf : Continuous f) (hg' : Continuous g') (hg : Continuous g) (hk : Continuous k)
    (e : g'.comp f = k.comp g) (x : NonUnitalK ℂ (I := A) 0) :
    nonUnitalKComparisonMap g' hg' 0 (nonUnitalKComparisonMap f hf 0 x) =
      nonUnitalKComparisonMap k hk 0 (nonUnitalKComparisonMap g hg 0 x) := by
  have h₁ := nonUnitalKComparisonMap_comp 0 f g' hf hg' (hg'.comp hf)
  have h₂ := nonUnitalKComparisonMap_comp 0 g k hg hk (hk.comp hg)
  exact DFunLike.congr_fun (h₁.symm.trans ((nonUnitalKComparisonMap_congr 0 e _ _).trans h₂)) x

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (B : Obj.{u} ℂ G) [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

theorem pointNatConj_map_ofHom {X X' : Obj.{u} ℂ singletonGroup} (f : EquivHom X X') :
    (pointNatConj.{u,v} μ B).map (ofHom f) = pointNatTargetMap.{u,v} μ B f := by
  let g := tensorLeftHom B (f.pullback (1 : G →* singletonGroup) continuous_const)
  have h : HEq ((pointNatTarget.{u,v} μ B).map (ofHom f)) (pointNatTargetMap.{u,v} μ B f) :=
    (heq_of_eq ((pointNatTarget_map_eq.{u,v} μ B f).trans (reducedLift_hom.{u,v} μ 0 g))).trans
      ((image_reducedFunctor_heq.{u,v} μ g).trans
        (kFunctor_map_heq.{max u v} (reducedAlgebraMap.{u,v} μ g)))
  exact eqToIso_conj_of_heq.{max u v} (pointNatTarget_obj.{u,v} μ B X)
    (pointNatTarget_obj.{u,v} μ B X') _ _ h

variable (p : HaarCrossedProduct B.alg.action μ) (hp : p * p = p) (hps : star p = p)

omit [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] in
theorem pointHom_natural_comp {X X' : Obj.{u} ℂ singletonGroup} (f : EquivHom X X') :
    (pointHom.{u,v} μ B p hp hps X').toNonUnitalAlgHom.comp f.toHom.toNonUnitalAlgHom =
      (reducedCrossed μ (tensorLeftHom B (f.pullback (1 : G →* singletonGroup)
        continuous_const))).comp (pointHom.{u,v} μ B p hp hps X).toNonUnitalAlgHom := by
  let g := f.pullback (1 : G →* singletonGroup) continuous_const
  refine NonUnitalAlgHom.ext fun r => ?_
  refine Eq.trans ?_ (universalReducedHaarMap_apply μ (tensorLeftHom B g).toHom
    (tensorLeftHom B g).equivariant (productElement μ B
      (X.pullback (1 : G →* singletonGroup) continuous_const) p r)).symm
  exact congrArg (universalRegularHaarComparison _ μ) (productElement_map μ B g p r)

theorem pointNatMap_hom {X X' : Obj.{u} ℂ singletonGroup} (f : EquivHom X X') :
    pointNatSourceMap.{u,v} (ofHom f) ≫ pointNatMap.{u,v} μ B p hp hps X' =
      pointNatMap.{u,v} μ B p hp hps X ≫ (pointNatConj.{u,v} μ B).map (ofHom f) := by
  rw [pointNatSource_map.{u,v}, pointNatConj_map_ofHom.{u,v}]
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro w
  exact nonUnitalKComparisonMap_square f.toHom.toNonUnitalAlgHom
    (pointHom.{u,v} μ B p hp hps X').toNonUnitalAlgHom
    (pointHom.{u,v} μ B p hp hps X).toNonUnitalAlgHom
    (reducedCrossed μ (tensorLeftHom B (f.pullback (1 : G →* singletonGroup) continuous_const)))
    (Criterion.Haar.continuous f)
    (continuous_nonUnitalCStarHom (pointHom.{u,v} μ B p hp hps X'))
    (continuous_nonUnitalCStarHom (pointHom.{u,v} μ B p hp hps X))
    (continuous_reducedCrossed μ
      (tensorLeftHom B (f.pullback (1 : G →* singletonGroup) continuous_const)))
    (pointHom_natural_comp.{u,v} μ B p hp hps f) w.down

end Bost.Criterion.Gamma
