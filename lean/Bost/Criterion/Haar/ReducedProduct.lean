module

public import Bost.Criterion.Haar.ReducedComparison
public import Bost.Criterion.Haar.ReducedExactCore
public import Bost.Criterion.Haar.SuspensionSquare
public import Bost.KK.Descent.Factorization.Product

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure CategoryTheory
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open KK KK.Factorization Statement LocallyCompact

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (A B : Obj.{u} ℂ G)

local instance reducedProductOrder (X : Obj.{u} ℂ G) : PartialOrder X.alg.carrier := CStarAlgebra.spectralOrder _
local instance reducedProductStarOrder (X : Obj.{u} ℂ G) : StarOrderedRing X.alg.carrier := CStarAlgebra.spectralOrderedRing _
local instance reducedProductCStar (X : Obj.{u} ℂ G) : NonUnitalCStarAlgebra (reducedCarrier μ X) :=
  universalReducedHaarCStarAlgebra X.alg.action μ

local instance reducedProductAdd (X : Obj.{u} ℂ G) :
    AddCommMonoid (reducedCarrier μ X) :=
  (reducedProductCStar (μ := μ) (X := X)).toNonUnitalNormedRing.toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

local instance reducedProductAddZero (X : Obj.{u} ℂ G) : AddZeroClass (reducedCarrier μ X) :=
  (reducedProductAdd (μ := μ) (X := X)).toAddMonoid.toAddZeroClass

local instance reducedProdObjRing : NonUnitalNormedRing (reducedCarrier μ (prodObj A B)) :=
  (reducedProductCStar (μ := μ) (X := prodObj A B)).toNonUnitalNormedRing

local instance reducedProdObjSpace : NormedSpace ℂ (reducedCarrier μ (prodObj A B)) :=
  (reducedProductCStar (μ := μ) (X := prodObj A B)).toNormedSpace

local instance reducedProdObjAdd : AddCommMonoid (reducedCarrier μ (prodObj A B)) :=
  reducedProductAdd (μ := μ) (X := prodObj A B)

local instance reducedProdObjAddOp : Add (reducedCarrier μ (prodObj A B)) :=
  (reducedProdObjAdd (μ := μ) (A := A) (B := B)).toAdd

local instance reducedProductStronglyContinuous : (prodAction A B).StronglyContinuous := (prodObj A B).continuous
local instance reducedProductPreservesStar : (prodAction A B).PreservesStar := (prodObj A B).admissible.1

theorem reducedCrossed_zero : reducedCrossed μ (EquivHom.zero A B) = 0 := by
  let F := reducedCrossed μ (EquivHom.zero A B)
  have h : (F : reducedCarrier μ A → reducedCarrier μ B) = 0 := by
    refine (denseRange_universalRegularHaarComparison A.alg.action μ).equalizer
      (continuous_reducedCrossed μ (EquivHom.zero A B)) continuous_const ?_
    funext a
    change universalReducedHaarMap μ (EquivHom.zero A B).toHom (EquivHom.zero A B).equivariant
      (universalRegularHaarComparison A.alg.action μ a) = 0
    rw [universalReducedHaarMap_apply]
    refine (congrArg (universalRegularHaarComparison B.alg.action μ) ?_).trans (map_zero _)
    apply HaarCrossedProduct.ext
    filter_upwards [HaarCrossedProduct.coe_mapCoefficients (μ := μ) (EquivHom.zero A B).toHom.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom (EquivHom.zero A B).toHom) (EquivHom.zero A B).equivariant a,
      Lp.coeFn_zero B.alg.carrier 1 μ] with g hg h0
    exact hg.trans h0.symm
  exact NonUnitalAlgHom.ext (congrFun h)

def reducedProductHom {X Y Z : Type*}
    [NonUnitalNormedRing X] [NormedSpace ℂ X] [NonUnitalNormedRing Y] [NormedSpace ℂ Y]
    [NonUnitalNormedRing Z] [NormedSpace ℂ Z]
    (f : X →ₙₐ[ℂ] Y) (g : X →ₙₐ[ℂ] Z) : X →ₙₐ[ℂ] (Y × Z) where
  toFun x := (f x,g x)
  map_zero' := Prod.ext (map_zero f) (map_zero g)
  map_add' x y := Prod.ext (map_add f x y) (map_add g x y)
  map_mul' x y := Prod.ext (map_mul f x y) (map_mul g x y)
  map_smul' r x := Prod.ext (map_smul f r x) (map_smul g r x)

def reducedProductCoordinates :=
  @reducedProductHom (reducedCarrier μ (prodObj A B)) (reducedCarrier μ A) (reducedCarrier μ B)
    (reducedProdObjRing (μ := μ) (A := A) (B := B)) (reducedProdObjSpace (μ := μ) (A := A) (B := B))
    (reducedProductCStar (μ := μ) (X := A)).toNonUnitalNormedRing
    (reducedProductCStar (μ := μ) (X := A)).toNormedSpace
    (reducedProductCStar (μ := μ) (X := B)).toNonUnitalNormedRing
    (reducedProductCStar (μ := μ) (X := B)).toNormedSpace
    (reducedCrossed μ (prodFst A B)) (reducedCrossed μ (prodSnd A B))

theorem continuous_reducedProductCoordinates : Continuous (reducedProductCoordinates μ A B) :=
  (continuous_reducedCrossed μ (prodFst A B)).prodMk (continuous_reducedCrossed μ (prodSnd A B))

def reducedProductInsert (x : reducedCarrier μ A × reducedCarrier μ B) : reducedCarrier μ (prodObj A B) :=
  reducedCrossed μ (prodInl A B) x.1 + reducedCrossed μ (prodInr A B) x.2

theorem continuous_reducedProductInsert : Continuous (reducedProductInsert μ A B) :=
  ((continuous_reducedCrossed μ (prodInl A B)).comp continuous_fst).add
    ((continuous_reducedCrossed μ (prodInr A B)).comp continuous_snd)

private theorem reducedProd_split {X Y Z : Obj.{u} ℂ G} (f : EquivHom X Y) (g : EquivHom Y Z)
    (h : f.comp g = EquivHom.zero X Z) (x : reducedCarrier μ X) :
    reducedCrossed μ g (reducedCrossed μ f x) = 0 := by
  have e := (reducedCrossed_comp μ f g).symm.trans ((congrArg (reducedCrossed μ) h).trans (reducedCrossed_zero μ X Z))
  exact DFunLike.congr_fun e x

private theorem reducedProd_split_id {X Y : Obj.{u} ℂ G} (f : EquivHom X Y) (g : EquivHom Y X)
    (h : f.comp g = EquivHom.id X) (x : reducedCarrier μ X) :
    reducedCrossed μ g (reducedCrossed μ f x) = x := by
  have e := (reducedCrossed_comp μ f g).symm.trans ((congrArg (reducedCrossed μ) h).trans (reducedCrossed_id μ X))
  exact DFunLike.congr_fun e x

theorem reducedProduct_rightInverse : Function.RightInverse (reducedProductInsert μ A B) (reducedProductCoordinates μ A B) := by
  intro x
  apply Prod.ext
  · change reducedCrossed μ (prodFst A B) (reducedProductInsert μ A B x) = x.1
    rw [reducedProductInsert,map_add,reducedProd_split_id μ (prodInl A B) (prodFst A B) rfl,
      reducedProd_split μ (prodInr A B) (prodFst A B) rfl,add_zero]
  · change reducedCrossed μ (prodSnd A B) (reducedProductInsert μ A B x) = x.2
    rw [reducedProductInsert,map_add,reducedProd_split μ (prodInl A B) (prodSnd A B) rfl,
      reducedProd_split_id μ (prodInr A B) (prodSnd A B) rfl,zero_add]

omit [T2Space G] [InnerRegular μ] in
private theorem crossedProduct_reconstruct (a : GAlgebra.Crossed μ (prodObj A B).alg) :
    crossed μ ((prodFst A B).comp (prodInl A B)) a + crossed μ ((prodSnd A B).comp (prodInr A B)) a = a := by
  let F := (prodFst A B).comp (prodInl A B)
  let H := (prodSnd A B).comp (prodInr A B)
  apply HaarCrossedProduct.ext
  filter_upwards [crossed_ae μ F a,crossed_ae μ H a,
    HaarCrossedProduct.coe_add (crossed μ F a) (crossed μ H a)] with g hg hh ha
  exact ha.trans (by rw [Pi.add_apply,hg,hh]; exact Prod.ext (add_zero _) (zero_add _))

theorem reducedProduct_leftInverse : Function.LeftInverse (reducedProductInsert μ A B) (reducedProductCoordinates μ A B) := by
  let W := prodObj A B
  let C := (reducedComparison μ W).hom
  have h : (reducedProductInsert μ A B ∘ reducedProductCoordinates μ A B) = id := by
    refine (denseRange_reducedComparison μ W).equalizer
      ((continuous_reducedProductInsert μ A B).comp (continuous_reducedProductCoordinates μ A B)) continuous_id ?_
    funext a
    change reducedCrossed μ (prodInl A B) (reducedCrossed μ (prodFst A B) (C a)) +
      reducedCrossed μ (prodInr A B) (reducedCrossed μ (prodSnd A B) (C a)) = C a
    let F := (prodFst A B).comp (prodInl A B)
    let H := (prodSnd A B).comp (prodInr A B)
    have h₁ := DFunLike.congr_fun (reducedCrossed_comp μ (prodFst A B) (prodInl A B)).symm (C a)
    have h₂ := DFunLike.congr_fun (reducedCrossed_comp μ (prodSnd A B) (prodInr A B)).symm (C a)
    have h₃ := reducedComparison_apply μ F a
    have h₄ := reducedComparison_apply μ H a
    have h₅ : C (crossed μ F a) + C (crossed μ H a) = C a := by
      exact (map_add C _ _).symm.trans (congrArg C (crossedProduct_reconstruct μ A B a))
    exact (congrArg₂ (·+·) (h₁.trans h₃) (h₂.trans h₄)).trans h₅
  exact congrFun h

end Bost.Criterion.Haar
