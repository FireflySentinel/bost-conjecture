module

public import Bost.Criterion.Haar.Functor
public import Bost.Statement.Reduced

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open KK Analytic Statement LocallyCompact

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {X Y Z : Obj.{u} 𝕜 G}

set_option backward.isDefEq.respectTransparency false

def regularReducedCrossed (f : EquivHom X Y) : Reduced μ X.alg →ₙₐ[𝕜] Reduced μ Y.alg :=
  (Statement.reducedMap μ f.toHom f.norm_le f.equivariant).toNonUnitalAlgHom

theorem continuous_regularReducedCrossed (f : EquivHom X Y) : Continuous (regularReducedCrossed μ f) :=
  Statement.continuous_reducedMap μ f.toHom f.norm_le f.equivariant

theorem regularReducedCrossed_apply (f : EquivHom X Y) (a : GAlgebra.Crossed μ X.alg) :
    regularReducedCrossed μ f (toReduced μ X.alg a) = toReduced μ Y.alg (crossed μ f a) := by
  have h := Statement.reducedMap_toReduced μ f.toHom f.norm_le f.equivariant a
  exact h

theorem regularReducedCrossed_id (X : Obj.{u} 𝕜 G) :
    regularReducedCrossed μ (EquivHom.id X) = NonUnitalAlgHom.id 𝕜 (Reduced μ X.alg) := by
  have h : (regularReducedCrossed μ (EquivHom.id X) : Reduced μ X.alg → Reduced μ X.alg) = id := by
    refine (denseRange_toReduced μ X.alg).equalizer (continuous_regularReducedCrossed μ (EquivHom.id X))
      continuous_id ?_
    funext a
    exact (regularReducedCrossed_apply μ (EquivHom.id X) a).trans
      (congrArg (toReduced μ X.alg) (DFunLike.congr_fun (crossed_id μ X) a))
  exact NonUnitalAlgHom.ext (congrFun h)

theorem regularReducedCrossed_comp (f : EquivHom X Y) (g : EquivHom Y Z) :
    regularReducedCrossed μ (f.comp g) = (regularReducedCrossed μ g).comp (regularReducedCrossed μ f) := by
  have h : (regularReducedCrossed μ (f.comp g) : Reduced μ X.alg → Reduced μ Z.alg) =
      (regularReducedCrossed μ g) ∘ (regularReducedCrossed μ f) := by
    refine (denseRange_toReduced μ X.alg).equalizer (continuous_regularReducedCrossed μ (f.comp g))
      ((continuous_regularReducedCrossed μ g).comp (continuous_regularReducedCrossed μ f)) ?_
    funext a
    exact (regularReducedCrossed_apply μ (f.comp g) a).trans
      ((congrArg (toReduced μ Z.alg) (DFunLike.congr_fun (crossed_comp μ f g) a)).trans
        ((regularReducedCrossed_apply μ g (crossed μ f a)).symm.trans
          (congrArg (regularReducedCrossed μ g) (regularReducedCrossed_apply μ f a).symm)))
  exact NonUnitalAlgHom.ext (congrFun h)

def regularReducedAlgebra (X : Obj.{u} 𝕜 G) : BanachAlgebraObject.{max (u + 1) v} 𝕜 where
  A := Reduced μ X.alg

def regularReducedAlgebraMap (f : EquivHom X Y) :
    regularReducedAlgebra μ X ⟶ regularReducedAlgebra μ Y :=
  ⟨regularReducedCrossed μ f, continuous_regularReducedCrossed μ f⟩

def regularReducedCrossedFunctor : StarObj.{u} 𝕜 G ⥤ BanachAlgebraObject.{max (u + 1) v} 𝕜 where
  obj X := regularReducedAlgebra μ X
  map f := regularReducedAlgebraMap μ f
  map_id X := BanachAlgebraObject.Hom.ext (regularReducedCrossed_id μ X)
  map_comp f g := BanachAlgebraObject.Hom.ext (regularReducedCrossed_comp μ f g)

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def regularReducedFunctor (j : ℤ) : StarObj.{u} 𝕜 G ⥤ AddCommGrpCat.{max (u + 1) v} :=
  regularReducedCrossedFunctor μ ⋙ BanachAlgebraObject.kFunctor j

end Bost.Criterion.Haar
