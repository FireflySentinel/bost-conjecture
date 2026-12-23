module

public import Bost.KK.ScalarIndex.HaarSingleton
public import Bost.Criterion.Haar.Descent
public import Bost.Analytic.IdempotentKZero
public import Bost.KK.ScalarIndex.Object

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.KK.ScalarIndex

open Analytic Statement LocallyCompact LocallyCompact.HaarCrossedProduct

universe u

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]


section Transport

variable {C : Type*} [Category C] [Preadditive C]
    (F : C ⥤ AddCommGrpCat.{u}) (P : C → AddCommGrpCat.{u}) (e : ∀ X, F.obj X ≅ P X)

def conjugateFunctor : C ⥤ AddCommGrpCat.{u} where
  obj := P
  map {X Y} a := (e X).inv ≫ F.map a ≫ (e Y).hom
  map_id X := by rw [F.map_id,Category.id_comp,Iso.inv_hom_id]
  map_comp {X Y Z} a b := by
    rw [F.map_comp,Category.assoc,Category.assoc]
    simp only [Category.assoc,Iso.hom_inv_id_assoc]

instance conjugateFunctorAdditive [F.Additive] : (conjugateFunctor F P e).Additive where
  map_add := by
    intro X Y a b
    change _ ≫ F.map (a+b) ≫ _ = _
    rw [F.map_add,Preadditive.add_comp,Preadditive.comp_add]
    rfl

end Transport

abbrev singletonKObject (X : Obj.{u} 𝕜 singletonGroup) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (NonUnitalK 𝕜 («I» := X.alg.carrier) 0)

def singletonToCrossed (X : Obj.{u} 𝕜 singletonGroup) :
    (Criterion.Haar.algebra singletonMeasure X).A →ₙₐ[𝕜] GAlgebra.Crossed singletonMeasure X.alg where
  toFun a := a
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def singletonFromCrossed (X : Obj.{u} 𝕜 singletonGroup) :
    GAlgebra.Crossed singletonMeasure X.alg →ₙₐ[𝕜] (Criterion.Haar.algebra singletonMeasure X).A where
  toFun a := a
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem continuous_singletonToCrossed (X : Obj.{u} 𝕜 singletonGroup) : Continuous (singletonToCrossed X) :=
  continuous_id

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem continuous_singletonFromCrossed (X : Obj.{u} 𝕜 singletonGroup) : Continuous (singletonFromCrossed X) :=
  continuous_id

def singletonAlgEval (X : Obj.{u} 𝕜 singletonGroup) :
    (Criterion.Haar.algebra singletonMeasure X).A →ₙₐ[𝕜] X.alg.carrier :=
  (singletonEval X).comp (singletonToCrossed X)

def singletonAlgKEquiv (X : Obj.{u} 𝕜 singletonGroup) :
    NonUnitalK 𝕜 («I» := (Criterion.Haar.algebra singletonMeasure X).A) 0 ≃+ NonUnitalK 𝕜 («I» := X.alg.carrier) 0 :=
  AddEquiv.ofBijective (nonUnitalKComparisonMap (singletonAlgEval X) (singletonEval_isometry X).continuous 0)
    (nonUnitalKComparisonMap_bijective (singletonAlgEval X) (singletonEval_isometry X).isEmbedding
      (singletonEval_surjective X) (singletonEval_isometry X).continuous 0)

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
def singletonLift : Obj.{u} 𝕜 singletonGroup ⥤ AddCommGrpCat.{u} where
  obj X := (BanachAlgebraObject.kFunctor.{u} 0).obj (Criterion.Haar.algebra singletonMeasure X)
  map a := Criterion.Haar.liftHom singletonMeasure 0 a
  map_id X := (Criterion.Haar.lift singletonMeasure 0).map_id X
  map_comp a b := Criterion.Haar.liftHom_comp singletonMeasure 0 a b

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
instance singletonLiftAdditive : (singletonLift (𝕜 := 𝕜)).Additive where
  map_add := (Criterion.Haar.lift singletonMeasure 0).map_add

def singletonKCatIso (X : Obj.{u} 𝕜 singletonGroup) : singletonLift.obj X ≅ singletonKObject X :=
  by
    change AddCommGrpCat.of (NonUnitalK 𝕜 («I» := (Criterion.Haar.algebra singletonMeasure X).A) 0) ≅
      AddCommGrpCat.of (NonUnitalK 𝕜 («I» := X.alg.carrier) 0)
    exact (singletonAlgKEquiv X).toAddCommGrpIso

def scalarKFunctor : Obj.{u} 𝕜 singletonGroup ⥤ AddCommGrpCat.{u} :=
  conjugateFunctor singletonLift singletonKObject singletonKCatIso

instance scalarKFunctorAdditive : (scalarKFunctor (𝕜 := 𝕜)).Additive :=
  conjugateFunctorAdditive _ _ _

def scalarKMap {X Y : Obj.{u} 𝕜 singletonGroup} (a : X ⟶ Y) :
    NonUnitalK 𝕜 («I» := X.alg.carrier) 0 →+ NonUnitalK 𝕜 («I» := Y.alg.carrier) 0 :=
  ((scalarKFunctor (𝕜 := 𝕜)).map a).hom

omit [NeZero (BottData.c 𝕜)] in
theorem singletonAlgKEquiv_from (X : Obj.{u} 𝕜 singletonGroup)
    (w : NonUnitalK 𝕜 («I» := GAlgebra.Crossed singletonMeasure X.alg) 0) :
    singletonAlgKEquiv X (nonUnitalKComparisonMap (singletonFromCrossed X)
      (continuous_singletonFromCrossed X) 0 w) = singletonKEquiv X 0 w :=
  DFunLike.congr_fun (nonUnitalKComparisonMap_comp 0 (singletonFromCrossed X)
    (singletonAlgEval X) (continuous_singletonFromCrossed X)
    (singletonEval_isometry X).continuous (singletonEval_isometry X).continuous).symm w

omit [NeZero (BottData.c 𝕜)] in
theorem singletonAlgKEquiv_to (X : Obj.{u} 𝕜 singletonGroup)
    (w : NonUnitalK 𝕜 («I» := (Criterion.Haar.algebra singletonMeasure X).A) 0) :
    singletonAlgKEquiv X w = singletonKEquiv X 0 (nonUnitalKComparisonMap (singletonToCrossed X)
      (continuous_singletonToCrossed X) 0 w) :=
  DFunLike.congr_fun (nonUnitalKComparisonMap_comp 0 (singletonToCrossed X)
    (singletonEval X) (continuous_singletonToCrossed X)
    (singletonEval_isometry X).continuous (singletonEval_isometry X).continuous) w

theorem scalarKMap_apply {X Y : Obj.{u} 𝕜 singletonGroup} (a : X ⟶ Y) (z : NonUnitalK 𝕜 («I» := X.alg.carrier) 0) :
    scalarKMap a z = singletonKEquiv Y 0 ((Criterion.Haar.descend singletonMeasure a) ((singletonKEquiv X 0).symm z)) := by
  have hX : (singletonAlgKEquiv X).symm z =
      nonUnitalKComparisonMap (singletonFromCrossed X)
        (continuous_singletonFromCrossed X) 0 ((singletonKEquiv X 0).symm z) :=
    (singletonAlgKEquiv X).injective (by
      rw [AddEquiv.apply_symm_apply, singletonAlgKEquiv_from, AddEquiv.apply_symm_apply])
  change singletonAlgKEquiv Y (Criterion.Haar.kHom 0 (Criterion.Haar.liftHom singletonMeasure 0 a)
    ((singletonAlgKEquiv X).symm z)) = _
  rw [hX, singletonAlgKEquiv_to]
  rfl

theorem scalarKMap_id (X : Obj.{u} 𝕜 singletonGroup) : scalarKMap (𝟙 X) = AddMonoidHom.id _ :=
  congrArg AddCommGrpCat.Hom.hom ((scalarKFunctor (𝕜 := 𝕜)).map_id X)

theorem scalarKMap_comp {X Y Z : Obj.{u} 𝕜 singletonGroup} (a : X ⟶ Y) (b : Y ⟶ Z) :
    scalarKMap (a≫b) = (scalarKMap b).comp (scalarKMap a) :=
  congrArg AddCommGrpCat.Hom.hom ((scalarKFunctor (𝕜 := 𝕜)).map_comp a b)

theorem scalarKMap_add {X Y : Obj.{u} 𝕜 singletonGroup} (a b : X ⟶ Y) : scalarKMap (a+b)=scalarKMap a+scalarKMap b :=
  congrArg AddCommGrpCat.Hom.hom ((scalarKFunctor (𝕜 := 𝕜)).map_add (f := a) (g := b))

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem singletonEval_natural {X Y : Obj.{u} 𝕜 singletonGroup} (f : EquivHom X Y) :
    (singletonEval Y).comp (Criterion.Haar.crossed singletonMeasure f) = f.toHom.toNonUnitalAlgHom.comp (singletonEval X) := by
  ext x
  change singletonEval Y (Criterion.Haar.crossed singletonMeasure f x)=f.toHom (singletonEval X x)
  exact singleton_ae_eval Y (coe_mapCoefficients f.toHom.toNonUnitalAlgHom (Criterion.Haar.continuous f) f.equivariant x)

end Bost.KK.ScalarIndex
