module

public import Bost.Criterion.Gamma.CornerPointBase
public import Bost.Criterion.Gamma.PointClass
public import Bost.Criterion.Gamma.TensorMor
public import Bost.KK.Orbit.ProperSourceDirac
public import Bost.KK.ScalarIndex.Omega
public import Bost.KK.Pullback
public import Bost.LocallyCompact.HaarReducedFunctoriality

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External KK.Orbit KK.ScalarIndex Haar Criterion.Haar
  TopSide

universe u v

attribute [local irreducible] HomotopyGroup.commGroup OAI.WeakPureInfiniteness.spatialAmbientCStar

attribute [-instance] Complex.instNormedField Complex.instDenselyNormedField

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance cornerPointNatOrder (X : Obj.{u} ℂ G) : PartialOrder X.alg.carrier :=
  CStarAlgebra.spectralOrder _

local instance cornerPointNatStarOrder (X : Obj.{u} ℂ G) : StarOrderedRing X.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

local instance cornerPointNatCStar (X : Obj.{u} ℂ G) : NonUnitalCStarAlgebra (reducedCarrier μ X) :=
  universalReducedHaarCStarAlgebra X.alg.action μ

variable (B : Obj.{u} ℂ G) (p : HaarCrossedProduct B.alg.action μ) (hp : p * p = p)
  (hps : star p = p)

variable [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

def pointNatSource : Obj.{u} ℂ singletonGroup ⥤ AddCommGrpCat.{max u v} :=
  scalarKFunctor.{u} (𝕜 := ℂ) ⋙ AddCommGrpCat.uliftFunctor.{v, u}

def pointNatTarget : Obj.{u} ℂ singletonGroup ⥤ AddCommGrpCat.{max u v} :=
  KK.pullback.{u} (𝕜 := ℂ) (1 : G →* singletonGroup) continuous_const ⋙ tensorLeftFunctor.{u,v} B ⋙
    reducedLift.{u,v} μ 0

theorem pointNatTarget_obj (Z : Obj.{u} ℂ singletonGroup) :
    (pointNatTarget.{u,v} μ B).obj Z = AddCommGrpCat.of (NonUnitalK.{max u v} ℂ (I := reducedCarrier μ
      (B.tensor (Z.pullback (1 : G →* singletonGroup) continuous_const))) 0) :=
  rfl

def pointNatConj : Obj.{u} ℂ singletonGroup ⥤ AddCommGrpCat.{max u v} :=
  ScalarIndex.conjugateFunctor (pointNatTarget.{u,v} μ B)
    (fun Z => AddCommGrpCat.of (NonUnitalK.{max u v} ℂ (I := reducedCarrier μ
      (B.tensor (Z.pullback (1 : G →* singletonGroup) continuous_const))) 0))
    (fun Z => eqToIso (pointNatTarget_obj.{u,v} μ B Z))

theorem pointNatSource_obj (Z : Obj.{u} ℂ singletonGroup) :
    (pointNatSource.{u,v}).obj Z = AddCommGrpCat.of (ULift.{v} (NonUnitalK.{u} ℂ (I := Z.alg.carrier) 0)) :=
  rfl

def pointNatMap (Z : Obj.{u} ℂ singletonGroup) :
    AddCommGrpCat.of (ULift.{v} (NonUnitalK.{u} ℂ (I := Z.alg.carrier) 0)) ⟶
      AddCommGrpCat.of (NonUnitalK.{max u v} ℂ (I := reducedCarrier μ
        (B.tensor (Z.pullback (1 : G →* singletonGroup) continuous_const))) 0) :=
  AddCommGrpCat.ofHom ((pointK.{u,v} μ B p hp hps Z).comp AddEquiv.ulift.toAddMonoidHom)

def pointNatApp (Z : Obj.{u} ℂ singletonGroup) :
    (pointNatSource.{u,v}).obj Z ⟶ (pointNatConj.{u,v} μ B).obj Z :=
  eqToHom (pointNatSource_obj.{u,v} Z) ≫ pointNatMap.{u,v} μ B p hp hps Z

end Bost.Criterion.Gamma
