module

public import Bost.KK.ScalarIndex.KFunctorNaturality

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup

open CategoryTheory

namespace Bost.KK.ScalarIndex

open Analytic Statement

universe u

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

abbrev scalarUnit : (scalarObj.{u,0} 𝕜 singletonGroup).alg.carrier := ULift.up (1 : 𝕜)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem scalarUnit_sq : scalarUnit (𝕜 := 𝕜)*scalarUnit (𝕜 := 𝕜)=scalarUnit (𝕜 := 𝕜) := by
  apply ULift.down_injective
  exact one_mul _

def scalarGenerator : NonUnitalK 𝕜 (I := (scalarObj.{u,0} 𝕜 singletonGroup).alg.carrier) 0 :=
  idealIdempotentKZero (𝕜 := 𝕜) (scalarUnit.{u} (𝕜 := 𝕜)) scalarUnit_sq

theorem scalarKMap_zero (X Y : Obj.{u} 𝕜 singletonGroup) : scalarKMap (0 : X ⟶ Y)=0 := by
  change ((scalarKFunctor (𝕜 := 𝕜)).map (0 : X ⟶ Y)).hom = 0
  rw [(scalarKFunctor (𝕜 := 𝕜)).map_zero]
  rfl

def omega (X : Obj.{u} 𝕜 singletonGroup) : (scalarObj.{u,0} 𝕜 singletonGroup ⟶ X) →+ NonUnitalK 𝕜 (I := X.alg.carrier) 0 where
  toFun a := scalarKMap a (scalarGenerator (𝕜 := 𝕜))
  map_zero' := by
    have h := scalarKMap_zero (scalarObj.{u,0} 𝕜 singletonGroup) X
    exact DFunLike.congr_fun h (scalarGenerator.{u} (𝕜 := 𝕜))
  map_add' a b := DFunLike.congr_fun (scalarKMap_add a b) (scalarGenerator.{u} (𝕜 := 𝕜))

theorem omega_natural {X Y : Obj.{u} 𝕜 singletonGroup} (f : X ⟶ Y) (a : scalarObj.{u,0} 𝕜 singletonGroup ⟶ X) :
    omega Y (a≫f) = scalarKMap f (omega X a) := by
  change scalarKMap (a≫f) (scalarGenerator.{u} (𝕜 := 𝕜)) =
    scalarKMap f (scalarKMap a (scalarGenerator.{u} (𝕜 := 𝕜)))
  exact DFunLike.congr_fun (scalarKMap_comp a f) (scalarGenerator.{u} (𝕜 := 𝕜))

theorem omega_hom (X : Obj.{u} 𝕜 singletonGroup) (f : EquivHom (scalarObj.{u,0} 𝕜 singletonGroup) X) :
    omega X (ofHom f) = idealIdempotentKZero (𝕜 := 𝕜) (f.toHom (scalarUnit.{u} (𝕜 := 𝕜))) (by rw [← map_mul,scalarUnit_sq]) := by
  change scalarKMap (ofHom f) (scalarGenerator (𝕜 := 𝕜)) = _
  rw [scalarKMap_ofHom]
  exact map_idealIdempotentKZero f.toHom.toNonUnitalAlgHom (Criterion.Haar.continuous f) _ _

def scalarProjectionHom (X : Obj.{u} 𝕜 singletonGroup)
    (p : X.alg.carrier) (hp : p*p=p) (hs : star p=p) :
    EquivHom (scalarObj.{u,0} 𝕜 singletonGroup) X where
  toHom :=
    { toFun := fun z => (scalarDown 𝕜 singletonGroup z) • p
      map_zero' := by rw [map_zero,zero_smul]
      map_add' z w := by rw [map_add,add_smul]
      map_mul' z w := by rw [map_mul,smul_mul_smul_comm,hp]
      map_smul' r z := by
        rw [map_smul,smul_eq_mul,smul_smul]
        rfl
      map_star' z := by rw [map_star,star_smul,hs] }
  equivariant g z := by
    have hg : g=1 := Subsingleton.elim _ _
    subst g
    rw [IsometricAction.one_apply,IsometricAction.one_apply]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem scalarProjectionHom_unit (X : Obj.{u} 𝕜 singletonGroup)
    (p : X.alg.carrier) (hp : p*p=p) (hs : star p=p) :
    (scalarProjectionHom X p hp hs).toHom (scalarUnit.{u} (𝕜 := 𝕜))=p := by
  change (1:𝕜) • p=p
  exact one_smul _ _

theorem omega_projection (X : Obj.{u} 𝕜 singletonGroup)
    (p : X.alg.carrier) (hp : p*p=p) (hs : star p=p) :
    omega X (ofHom (scalarProjectionHom X p hp hs))=
      idealIdempotentKZero p hp := by
  change scalarKMap (ofHom (scalarProjectionHom X p hp hs)) (scalarGenerator (𝕜 := 𝕜))=_
  rw [scalarKMap_ofHom]
  exact map_idealIdempotentKZero_eq (scalarProjectionHom X p hp hs).toHom.toNonUnitalAlgHom
    (Criterion.Haar.continuous (scalarProjectionHom X p hp hs)) (scalarUnit.{u} (𝕜 := 𝕜))
    scalarUnit_sq p hp (scalarProjectionHom_unit X p hp hs)

end Bost.KK.ScalarIndex
