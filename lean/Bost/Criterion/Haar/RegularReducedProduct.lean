module

public import Bost.Criterion.Haar.RealReducedFunctorBase
public import Bost.Criterion.Haar.SuspensionSquare
public import Bost.KK.Descent.Factorization.Product

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure CategoryTheory

namespace Bost.Criterion.Haar

open KK KK.Factorization Statement LocallyCompact

universe u v

set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (A B : Obj.{u} 𝕜 G)

local instance regularReducedProductStronglyContinuous : (prodAction A B).StronglyContinuous :=
  (prodObj A B).continuous
local instance regularReducedProductPreservesStar : (prodAction A B).PreservesStar :=
  (prodObj A B).admissible.1

local notation:max "Red" X:arg => Reduced μ (Obj.alg X)

theorem regularReducedCrossed_zero : regularReducedCrossed μ (EquivHom.zero A B) = 0 := by
  let F := regularReducedCrossed μ (EquivHom.zero A B)
  have h : (F : Red A → Red B) = 0 := by
    refine (denseRange_toReduced μ A.alg).equalizer
      (continuous_regularReducedCrossed μ (EquivHom.zero A B)) continuous_const ?_
    funext a
    have hf := regularReducedCrossed_apply μ (EquivHom.zero A B) a
    refine hf.trans ((congrArg (toReduced μ B.alg) ?_).trans (map_zero _))
    apply HaarCrossedProduct.ext
    filter_upwards [crossed_ae μ (EquivHom.zero A B) a, Lp.coeFn_zero B.alg.carrier 1 μ] with g hg h0
    exact hg.trans h0.symm
  exact NonUnitalAlgHom.ext (congrFun h)

def regularReducedProductCoordinates : Red (prodObj A B) →ₙₐ[𝕜] (Red A × Red B) where
  toFun x := (regularReducedCrossed μ (prodFst A B) x,regularReducedCrossed μ (prodSnd A B) x)
  map_zero' := Prod.ext (map_zero _) (map_zero _)
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)
  map_mul' x y := Prod.ext (map_mul _ x y) (map_mul _ x y)
  map_smul' r x := Prod.ext (map_smul _ r x) (map_smul _ r x)

theorem continuous_regularReducedProductCoordinates : Continuous (regularReducedProductCoordinates μ A B) :=
  (continuous_regularReducedCrossed μ (prodFst A B)).prodMk (continuous_regularReducedCrossed μ (prodSnd A B))

def regularReducedProductInsert (x : Red A × Red B) : Red (prodObj A B) :=
  regularReducedCrossed μ (prodInl A B) x.1 + regularReducedCrossed μ (prodInr A B) x.2

theorem continuous_regularReducedProductInsert : Continuous (regularReducedProductInsert μ A B) :=
  ((continuous_regularReducedCrossed μ (prodInl A B)).comp continuous_fst).add
    ((continuous_regularReducedCrossed μ (prodInr A B)).comp continuous_snd)

private theorem regularReducedProd_split {X Y Z : Obj.{u} 𝕜 G} (f : EquivHom X Y) (g : EquivHom Y Z)
    (h : f.comp g = EquivHom.zero X Z) (x : Red X) :
    regularReducedCrossed μ g (regularReducedCrossed μ f x) = 0 := by
  have e := (regularReducedCrossed_comp μ f g).symm.trans ((congrArg (regularReducedCrossed μ) h).trans (regularReducedCrossed_zero μ X Z))
  exact DFunLike.congr_fun e x

private theorem regularReducedProd_split_id {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) (g : EquivHom Y X)
    (h : f.comp g = EquivHom.id X) (x : Red X) :
    regularReducedCrossed μ g (regularReducedCrossed μ f x) = x := by
  have e := (regularReducedCrossed_comp μ f g).symm.trans ((congrArg (regularReducedCrossed μ) h).trans (regularReducedCrossed_id μ X))
  exact DFunLike.congr_fun e x

theorem regularReducedProduct_rightInverse : Function.RightInverse (regularReducedProductInsert μ A B) (regularReducedProductCoordinates μ A B) := by
  intro x
  apply Prod.ext
  · change regularReducedCrossed μ (prodFst A B) (regularReducedProductInsert μ A B x) = x.1
    rw [regularReducedProductInsert,map_add,regularReducedProd_split_id μ (prodInl A B) (prodFst A B) rfl,
      regularReducedProd_split μ (prodInr A B) (prodFst A B) rfl,add_zero]
  · change regularReducedCrossed μ (prodSnd A B) (regularReducedProductInsert μ A B x) = x.2
    rw [regularReducedProductInsert,map_add,regularReducedProd_split μ (prodInl A B) (prodSnd A B) rfl,
      regularReducedProd_split_id μ (prodInr A B) (prodSnd A B) rfl,zero_add]

omit [InnerRegular μ] [T2Space G] in
private theorem crossedProduct_reconstruct (a : GAlgebra.Crossed μ (prodObj A B).alg) :
    crossed μ ((prodFst A B).comp (prodInl A B)) a + crossed μ ((prodSnd A B).comp (prodInr A B)) a = a := by
  let F := (prodFst A B).comp (prodInl A B)
  let H := (prodSnd A B).comp (prodInr A B)
  apply HaarCrossedProduct.ext
  filter_upwards [crossed_ae μ F a,crossed_ae μ H a,
    HaarCrossedProduct.coe_add (crossed μ F a) (crossed μ H a)] with g hg hh ha
  exact ha.trans (by rw [Pi.add_apply,hg,hh]; exact Prod.ext (add_zero _) (zero_add _))

theorem regularReducedProduct_leftInverse : Function.LeftInverse (regularReducedProductInsert μ A B) (regularReducedProductCoordinates μ A B) := by
  let W := prodObj A B
  let C := toReduced μ W.alg
  have h : (regularReducedProductInsert μ A B ∘ regularReducedProductCoordinates μ A B) = id := by
    refine (denseRange_toReduced μ W.alg).equalizer
      ((continuous_regularReducedProductInsert μ A B).comp (continuous_regularReducedProductCoordinates μ A B)) continuous_id ?_
    funext a
    change regularReducedCrossed μ (prodInl A B) (regularReducedCrossed μ (prodFst A B) (C a)) +
      regularReducedCrossed μ (prodInr A B) (regularReducedCrossed μ (prodSnd A B) (C a)) = C a
    let F := (prodFst A B).comp (prodInl A B)
    let H := (prodSnd A B).comp (prodInr A B)
    have h₁ := DFunLike.congr_fun (regularReducedCrossed_comp μ (prodFst A B) (prodInl A B)).symm (C a)
    have h₂ := DFunLike.congr_fun (regularReducedCrossed_comp μ (prodSnd A B) (prodInr A B)).symm (C a)
    have h₃ := regularReducedCrossed_apply μ F a
    have h₄ := regularReducedCrossed_apply μ H a
    have h₅ : C (crossed μ F a) + C (crossed μ H a) = C a := by
      exact (map_add C _ _).symm.trans (congrArg C (crossedProduct_reconstruct μ A B a))
    exact (congrArg₂ (·+·) (h₁.trans h₃) (h₂.trans h₄)).trans h₅
  exact congrFun h

end Bost.Criterion.Haar
