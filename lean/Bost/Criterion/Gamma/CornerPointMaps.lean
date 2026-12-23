module

public import Bost.Criterion.Gamma.CornerPointFunctor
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

local instance cornerPointHomOrder (X : Obj.{u} ℂ G) : PartialOrder X.alg.carrier :=
  CStarAlgebra.spectralOrder _

local instance cornerPointHomStarOrder (X : Obj.{u} ℂ G) : StarOrderedRing X.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

local instance cornerPointHomCStar (X : Obj.{u} ℂ G) : NonUnitalCStarAlgebra (reducedCarrier μ X) :=
  universalReducedHaarCStarAlgebra X.alg.action μ

variable (B : Obj.{u} ℂ G) (p : HaarCrossedProduct B.alg.action μ) (hp : p * p = p)
  (hps : star p = p)

variable [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

universe w in
omit [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] in
theorem eqToIso_conj_of_heq {a b c d : AddCommGrpCat.{w}} (q : a = c) (r : b = d) (m : a ⟶ b)
    (n : c ⟶ d) (h : HEq m n) : (eqToIso q).inv ≫ m ≫ (eqToIso r).hom = n := by
  subst q r
  cases h
  exact (Category.id_comp _).trans (Category.comp_id _)

def pointNatSourceMap {X X' : Obj.{u} ℂ singletonGroup} (a : X ⟶ X') :
    AddCommGrpCat.of (ULift.{v} (NonUnitalK.{u} ℂ (I := X.alg.carrier) 0)) ⟶
      AddCommGrpCat.of (ULift.{v} (NonUnitalK.{u} ℂ (I := X'.alg.carrier) 0)) :=
  eqToHom (pointNatSource_obj.{u,v} X).symm ≫ (pointNatSource.{u,v}).map a ≫
    eqToHom (pointNatSource_obj.{u,v} X')

def pointNatTargetMap {X X' : Obj.{u} ℂ singletonGroup} (f : EquivHom X X') :=
  AddCommGrpCat.ofHom (nonUnitalKComparisonMap.{max u v}
    (reducedCrossed μ (tensorLeftHom B (f.pullback (1 : G →* singletonGroup) continuous_const)))
    (continuous_reducedCrossed μ
      (tensorLeftHom B (f.pullback (1 : G →* singletonGroup) continuous_const))) 0)

universe w in
omit [NeZero (BottData.c ℂ)] in
theorem kFunctor_map_heq {C C' : BanachAlgebraObject.{w} ℂ} (h : C ⟶ C') :
    HEq ((BanachAlgebraObject.kFunctor.{w} 0).map h)
      (AddCommGrpCat.ofHom (nonUnitalKComparisonMap.{w} h.hom h.continuous 0)) :=
  HEq.rfl

omit [NeZero (BottData.c ℂ)] in
set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem image_reducedFunctor_heq {W W' : Obj.{u} ℂ G} (g : EquivHom W W') :
    HEq (image (reducedFunctor.{u,v} μ 0) g)
      ((BanachAlgebraObject.kFunctor.{max u v} 0).map (reducedAlgebraMap.{u,v} μ g)) :=
  HEq.rfl

attribute [local irreducible] Bost.Criterion.Haar.reducedLift tensorMor in
theorem pointNatTarget_map_eq {X X' : Obj.{u} ℂ singletonGroup} (f : EquivHom X X') :
    (pointNatTarget.{u,v} μ B).map (ofHom f) = (reducedLift.{u,v} μ 0).map
      (ofHom (tensorLeftHom B (f.pullback (1 : G →* singletonGroup) continuous_const))) := by
  refine (show (pointNatTarget.{u,v} μ B).map (ofHom f) = (reducedLift.{u,v} μ 0).map
    (tensorMor ((KK.pullback.{u} (𝕜 := ℂ) (1 : G →* singletonGroup) continuous_const).map
      (ofHom f)) B) from rfl).trans (congrArg (reducedLift.{u,v} μ 0).map ?_)
  exact (congrArg (fun m => tensorMor m B) (pullback_map_ofHom _ _ f)).trans (tensorMor_ofHom_corner B _)

end Bost.Criterion.Gamma
