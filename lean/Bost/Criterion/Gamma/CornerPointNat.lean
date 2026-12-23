module

public import Bost.Criterion.Gamma.CornerPointNatHom
public import Bost.Criterion.Naturality

@[expose] public noncomputable section

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.Analytic.nonUnitalKComparisonMap
  Bost.LocallyCompact.faithfulCoefficientHilbert Bost.LocallyCompact.faithfulCoefficientRepresentation

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External KK.Orbit KK.ScalarIndex Haar Criterion.Haar
  TopSide

universe u v

attribute [local irreducible] HomotopyGroup.commGroup OAI.WeakPureInfiniteness.spatialAmbientCStar

attribute [-instance] Complex.instNormedField Complex.instDenselyNormedField

theorem app_of_square {C D : Type*} [Category C] [Category D] (U V : C ⥤ D) {X X' : C} {S S' : D}
    (h₁ : U.obj X = S) (h₂ : U.obj X' = S') (t : S ⟶ V.obj X) (t' : S' ⟶ V.obj X') (a : X ⟶ X')
    (h : (eqToHom h₁.symm ≫ U.map a ≫ eqToHom h₂) ≫ t' = t ≫ V.map a) :
    U.map a ≫ (eqToHom h₂ ≫ t') = (eqToHom h₁ ≫ t) ≫ V.map a := by
  subst h₁ h₂
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

theorem square_of_app {C D : Type*} [Category C] [Category D] (U V : C ⥤ D) {X X' : C} {S S' : D}
    (h₁ : U.obj X = S) (h₂ : U.obj X' = S') (t : S ⟶ V.obj X) (t' : S' ⟶ V.obj X') (a : X ⟶ X')
    (h : U.map a ≫ (eqToHom h₂ ≫ t') = (eqToHom h₁ ≫ t) ≫ V.map a) :
    (eqToHom h₁.symm ≫ U.map a ≫ eqToHom h₂) ≫ t' = t ≫ V.map a := by
  subst h₁ h₂
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance cornerPointNaturalityOrder (X : Obj.{u} ℂ G) : PartialOrder X.alg.carrier :=
  CStarAlgebra.spectralOrder _

local instance cornerPointNaturalityStarOrder (X : Obj.{u} ℂ G) : StarOrderedRing X.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

local instance cornerPointNaturalityCStar (X : Obj.{u} ℂ G) : NonUnitalCStarAlgebra (reducedCarrier μ X) :=
  universalReducedHaarCStarAlgebra X.alg.action μ

variable (B : Obj.{u} ℂ G) (p : HaarCrossedProduct B.alg.action μ) (hp : p * p = p)
  (hps : star p = p)

variable [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

theorem pointNatMap_naturality {X X' : Obj.{u} ℂ singletonGroup} (a : X ⟶ X') :
    pointNatSourceMap.{u,v} a ≫ pointNatMap.{u,v} μ B p hp hps X' =
      pointNatMap.{u,v} μ B p hp hps X ≫ (pointNatConj.{u,v} μ B).map a :=
  square_of_app (pointNatSource.{u,v}) (pointNatConj.{u,v} μ B) (pointNatSource_obj.{u,v} X)
    (pointNatSource_obj.{u,v} X') (pointNatMap.{u,v} μ B p hp hps X)
    (pointNatMap.{u,v} μ B p hp hps X') a
    (Criterion.naturality (U := pointNatSource.{u,v}) (V := pointNatConj.{u,v} μ B)
      (pointNatApp.{u,v} μ B p hp hps) (fun {X X'} f =>
        app_of_square (pointNatSource.{u,v}) (pointNatConj.{u,v} μ B) (pointNatSource_obj.{u,v} X)
          (pointNatSource_obj.{u,v} X') (pointNatMap.{u,v} μ B p hp hps X)
          (pointNatMap.{u,v} μ B p hp hps X') (ofHom f) (pointNatMap_hom.{u,v} μ B p hp hps f)) a)

end Bost.Criterion.Gamma
