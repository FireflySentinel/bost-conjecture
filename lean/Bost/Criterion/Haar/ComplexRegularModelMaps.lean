module

public import Bost.Criterion.Haar.ComplexReducedModel
public import Bost.Criterion.Haar.RealReducedFunctorBase
public import Bost.Criterion.Haar.Cylinder

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

open MeasureTheory MeasureTheory.Measure CategoryTheory
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open Analytic KK LocallyCompact Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {X Y : Obj.{u} ℂ G}

attribute [local instance] reducedCarrierCStar reducedCoeffOrder reducedCoeffStarOrder

def packedReducedModel (X : Obj.{u} ℂ G) :
    IsometricStarAlgebraEquiv ℂ (reducedCarrier μ X) (Reduced μ X.alg) :=
  canonicalObj_eq X ▸ complexReducedModel μ X.alg.action

def packedReducedModelMap (X : Obj.{u} ℂ G) :=
  isometricStarForward (packedReducedModel μ X)

theorem continuous_packedReducedModelMap (X : Obj.{u} ℂ G) :
    Continuous (packedReducedModelMap μ X) :=
  continuous_isometricStarForward (packedReducedModel μ X)

theorem packedReducedModelMap_canonical (X : Obj.{u} ℂ G) :
    packedReducedModelMap μ (canonicalObj X) = isometricStarForward (complexReducedModel μ X.alg.action) :=
  rfl

theorem packedReducedModelMap_apply (X : Obj.{u} ℂ G) (a : GAlgebra.Crossed μ X.alg) :
    packedReducedModelMap μ X ((reducedComparison μ X).hom a) = toReduced μ X.alg a := by
  obtain ⟨Y,rfl⟩ : ∃ Y, canonicalObj Y = X := ⟨X, canonicalObj_eq X⟩
  rw [packedReducedModelMap_canonical,reducedComparison_canonical]
  have h := complexReducedModel_apply μ Y.alg.action a
  exact h

theorem packedReducedModelMap_natural (f : EquivHom X Y) (x : reducedCarrier μ X) :
    packedReducedModelMap μ Y (reducedCrossed μ f x) =
      regularReducedCrossed μ f (packedReducedModelMap μ X x) := by
  have ht := (denseRange_reducedComparison μ X).equalizer
    ((continuous_packedReducedModelMap μ Y).comp (continuous_reducedCrossed μ f))
    ((continuous_regularReducedCrossed μ f).comp (continuous_packedReducedModelMap μ X))
  apply congrFun (ht ?_) x
  funext a
  change packedReducedModelMap μ Y (reducedCrossed μ f ((reducedComparison μ X).hom a)) =
    regularReducedCrossed μ f (packedReducedModelMap μ X ((reducedComparison μ X).hom a))
  have h₁ := congrArg (packedReducedModelMap μ Y) (reducedComparison_apply μ f a)
  have h₂ := packedReducedModelMap_apply μ Y (crossed μ f a)
  have h₃ := regularReducedCrossed_apply μ f a
  have h₄ := congrArg (regularReducedCrossed μ f) (packedReducedModelMap_apply μ X a)
  exact h₁.trans (h₂.trans (h₃.symm.trans h₄.symm))


variable [BottData ℂ] [NeZero (BottData.d ℂ)]

universe w

def intoK (B : BanachAlgebraObject.{w} ℂ) (j : ℤ) :
    NonUnitalK ℂ (I := B.A) j →+ ↑((BanachAlgebraObject.kFunctor j).obj B) :=
  AddMonoidHom.id _

def outK (B : BanachAlgebraObject.{w} ℂ) (j : ℤ) :
    ↑((BanachAlgebraObject.kFunctor j).obj B) →+ NonUnitalK ℂ (I := B.A) j :=
  AddMonoidHom.id _

private theorem outK_map {B C : BanachAlgebraObject.{w} ℂ} (g : B ⟶ C) (j : ℤ)
    (x : ↑((BanachAlgebraObject.kFunctor j).obj B)) :
    outK C j (((BanachAlgebraObject.kFunctor j).map g).hom x) =
      nonUnitalKComparisonMap g.hom g.continuous j (outK B j x) := rfl

private theorem outK_intoK (B : BanachAlgebraObject.{w} ℂ) (j : ℤ)
    (x : NonUnitalK ℂ (I := B.A) j) : outK B j (intoK B j x) = x := rfl

private theorem intoK_bijective (B : BanachAlgebraObject.{w} ℂ) (j : ℤ) :
    Function.Bijective (intoK B j) := Function.bijective_id

private theorem outK_bijective (B : BanachAlgebraObject.{w} ℂ) (j : ℤ) :
    Function.Bijective (outK B j) := Function.bijective_id

private theorem outK_injective (B : BanachAlgebraObject.{w} ℂ) (j : ℤ) :
    Function.Injective (outK B j) := Function.injective_id

def packedHom (X : Obj.{u} ℂ G) :
    (reducedAlgebra μ X).A →ₙₐ[ℂ] (regularReducedAlgebra μ X).A :=
  packedReducedModelMap μ X

omit [BottData ℂ] [NeZero (BottData.d ℂ)] in
private theorem continuous_packedHom (X : Obj.{u} ℂ G) : Continuous (packedHom μ X) :=
  continuous_packedReducedModelMap μ X

def packedSourceK (X : Obj.{u} ℂ G) (j : ℤ) :=
  nonUnitalKComparisonMap (packedHom μ X)
    (show Continuous (packedHom μ X) from continuous_packedReducedModelMap μ X) j

private theorem packedSourceK_bijective (X : Obj.{u} ℂ G) (j : ℤ) :
    Function.Bijective (packedSourceK μ X j) :=
  nonUnitalKComparisonMap_bijective (packedHom μ X)
    (AddMonoidHomClass.isometry_of_norm (packedHom μ X)
      (packedReducedModel μ X).toLinearIsometryEquiv.norm_map).isEmbedding
    (packedReducedModel μ X).toLinearIsometryEquiv.surjective
    (continuous_packedHom μ X) j

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem reducedFunctor_obj_eq (X : Obj.{u} ℂ G) (j : ℤ) :
    (reducedFunctor μ j).obj X = (BanachAlgebraObject.kFunctor j).obj (reducedAlgebra μ X) := rfl

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem regularReducedFunctor_obj_eq (X : Obj.{u} ℂ G) (j : ℤ) :
    (regularReducedFunctor μ j).obj X =
      (BanachAlgebraObject.kFunctor j).obj (regularReducedAlgebra μ X) := rfl

section Transport

universe w₁ w₂

variable {B₁ B₁' : BanachAlgebraObject.{w₁} ℂ} {B₂ B₂' : BanachAlgebraObject.{w₂} ℂ} (j : ℤ)
  {O₁ O₁' : AddCommGrpCat.{w₁}} {O₂ O₂' : AddCommGrpCat.{w₂}}

def transportK (p : O₁ = (BanachAlgebraObject.kFunctor j).obj B₁)
    (q : O₂ = (BanachAlgebraObject.kFunctor j).obj B₂)
    (m : NonUnitalK ℂ (I := B₁.A) j →+ NonUnitalK ℂ (I := B₂.A) j) : O₁ →+ O₂ :=
  (eqToHom q.symm).hom.comp (((intoK B₂ j).comp (m.comp (outK B₁ j))).comp (eqToHom p).hom)

theorem transportK_bijective (p : O₁ = (BanachAlgebraObject.kFunctor j).obj B₁)
    (q : O₂ = (BanachAlgebraObject.kFunctor j).obj B₂)
    (m : NonUnitalK ℂ (I := B₁.A) j →+ NonUnitalK ℂ (I := B₂.A) j) (hm : Function.Bijective m) :
    Function.Bijective (transportK j p q m) :=
  (ConcreteCategory.bijective_of_isIso (eqToHom q.symm)).comp
    (((intoK_bijective B₂ j).comp (hm.comp (outK_bijective B₁ j))).comp
      (ConcreteCategory.bijective_of_isIso (eqToHom p)))

theorem transportK_natural (p : O₁ = (BanachAlgebraObject.kFunctor j).obj B₁)
    (q : O₂ = (BanachAlgebraObject.kFunctor j).obj B₂)
    (p' : O₁' = (BanachAlgebraObject.kFunctor j).obj B₁')
    (q' : O₂' = (BanachAlgebraObject.kFunctor j).obj B₂')
    (m : NonUnitalK ℂ (I := B₁.A) j →+ NonUnitalK ℂ (I := B₂.A) j)
    (m' : NonUnitalK ℂ (I := B₁'.A) j →+ NonUnitalK ℂ (I := B₂'.A) j)
    (g₁ : B₁ ⟶ B₁') (g₂ : B₂ ⟶ B₂') (α : O₁ ⟶ O₁') (β : O₂ ⟶ O₂')
    (hα : α ≫ eqToHom p' = eqToHom p ≫ (BanachAlgebraObject.kFunctor j).map g₁)
    (hβ : (BanachAlgebraObject.kFunctor j).map g₂ ≫ eqToHom q'.symm = eqToHom q.symm ≫ β)
    (e : m'.comp (nonUnitalKComparisonMap g₁.hom g₁.continuous j) =
      (nonUnitalKComparisonMap g₂.hom g₂.continuous j).comp m) :
    (transportK j p' q' m').comp α.hom = β.hom.comp (transportK j p q m) := by
  subst p q p' q'
  have h₁ : α = (BanachAlgebraObject.kFunctor j).map g₁ :=
    (Category.comp_id _).symm.trans (hα.trans (Category.id_comp _))
  have h₂ : β = (BanachAlgebraObject.kFunctor j).map g₂ :=
    (Category.id_comp _).symm.trans (hβ.symm.trans (Category.comp_id _))
  subst h₁ h₂
  apply AddMonoidHom.ext
  intro x
  exact DFunLike.congr_fun e (outK B₁ j x)

end Transport

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
def packedReducedModelK (X : Obj.{u} ℂ G) (j : ℤ) :
    (reducedFunctor μ j).obj X →+ (regularReducedFunctor μ j).obj X :=
  transportK j (reducedFunctor_obj_eq μ X j) (regularReducedFunctor_obj_eq μ X j)
    (packedSourceK μ X j)

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem packedReducedModelK_bijective (X : Obj.{u} ℂ G) (j : ℤ) :
    Function.Bijective (packedReducedModelK μ X j) :=
  transportK_bijective j _ _ _ (packedSourceK_bijective μ X j)

omit [BottData ℂ] [NeZero (BottData.d ℂ)] in
private theorem packedHom_natural (f : EquivHom X Y) :
    (packedHom μ Y).comp (reducedAlgebraMap μ f).hom =
      (regularReducedAlgebraMap μ f).hom.comp (packedHom μ X) :=
  NonUnitalAlgHom.ext (packedReducedModelMap_natural μ f)

private theorem packedSourceK_natural (f : EquivHom X Y) (j : ℤ) :
    (packedSourceK μ Y j).comp
        (nonUnitalKComparisonMap (reducedAlgebraMap μ f).hom (reducedAlgebraMap μ f).continuous j) =
      (nonUnitalKComparisonMap (regularReducedAlgebraMap μ f).hom
          (regularReducedAlgebraMap μ f).continuous j).comp (packedSourceK μ X j) :=
  nonUnitalKComparisonMap_natural j (reducedAlgebraMap μ f).hom
    (regularReducedAlgebraMap μ f).hom (packedHom μ X) (packedHom μ Y)
    (reducedAlgebraMap μ f).continuous (regularReducedAlgebraMap μ f).continuous
    (continuous_packedHom μ X) (continuous_packedHom μ Y) (packedHom_natural μ f)

private theorem transported_square {B₁ B₂ : BanachAlgebraObject.{w} ℂ} {C₁ C₂ : Type*}
    [AddCommGroup C₁] [AddCommGroup C₂] (g : B₁ ⟶ B₂) (j : ℤ)
    (p₁ : NonUnitalK ℂ (I := B₁.A) j →+ C₁) (p₂ : NonUnitalK ℂ (I := B₂.A) j →+ C₂)
    (h : C₁ →+ C₂)
    (e : p₂.comp (nonUnitalKComparisonMap g.hom g.continuous j) = h.comp p₁) :
    (p₂.comp (outK B₂ j)).comp ((BanachAlgebraObject.kFunctor j).map g).hom =
      h.comp (p₁.comp (outK B₁ j)) := by
  apply AddMonoidHom.ext
  intro x
  exact DFunLike.congr_fun e (outK B₁ j x)

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem packedReducedModelK_natural (f : EquivHom X Y) (j : ℤ) :
    (packedReducedModelK μ Y j).comp ((image (reducedFunctor μ j) f).hom) =
      ((image (regularReducedFunctor μ j) f).hom).comp (packedReducedModelK μ X j) :=
  transportK_natural j (reducedFunctor_obj_eq μ X j) (regularReducedFunctor_obj_eq μ X j)
    (reducedFunctor_obj_eq μ Y j) (regularReducedFunctor_obj_eq μ Y j)
    (packedSourceK μ X j) (packedSourceK μ Y j) (reducedAlgebraMap μ f)
    (regularReducedAlgebraMap μ f) (image (reducedFunctor μ j) f)
    (image (regularReducedFunctor μ j) f)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (packedSourceK_natural μ f j)

end Bost.Criterion.Haar
