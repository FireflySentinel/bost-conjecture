module

public import Bost.Criterion.Haar.RealReducedIsometry
public import Bost.Criterion.Haar.RealReducedComplexification
public import Bost.Criterion.Haar.ReducedFunctorBase

@[expose] public noncomputable section

open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open KK Statement LocallyCompact Analytic KTheory KK.Complexify

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK

attribute [-instance] Complex.instNormedField Complex.instDenselyNormedField

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule
  GAlgebra.scalarTower GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {X Y : Obj.{u} ℝ G} (f : EquivHom X Y)

local instance realReducedComplexMapOrder (X : Obj.{u} ℝ G) : PartialOrder (Complexify.obj X).alg.carrier :=
  CStarAlgebra.spectralOrder _
local instance realReducedComplexMapStarOrder (X : Obj.{u} ℝ G) : StarOrderedRing (Complexify.obj X).alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance realReducedComplexCarrier (X : Obj.{u} ℝ G) :
    NonUnitalCStarAlgebra ↥(UniversalReducedHaarCrossedProduct (Complexify.obj X).alg.action μ) :=
  universalReducedHaarCStarAlgebra (Complexify.obj X).alg.action μ
local instance (priority := 2000) realReducedComplexCarrierAdd (X : Obj.{u} ℝ G) :
    AddCommMonoid (reducedCarrier μ (Complexify.obj X)) :=
  (realReducedComplexCarrier μ X).toNonUnitalNormedRing.toAddCommMonoid
local instance realReducedMapRealStrong (X : Obj.{u} ℝ G) :
    (realAlgebra X.alg.carrier X.alg.action).action.StronglyContinuous := X.continuous
local instance realReducedMapRealStar (X : Obj.{u} ℝ G) :
    (realAlgebra X.alg.carrier X.alg.action).action.PreservesStar := X.admissible.1

local notation:max "haarForm" U:arg =>
  HaarComplexification.equiv (GAlgebra.action (Obj.alg U))
    (GAlgebra.action (Obj.alg (Complexify.obj U))) μ (Complexify.form U)

omit [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] in
private theorem haarComplexCrossed_re (a : GAlgebra.Crossed μ (Complexify.obj X).alg) :
    (haarForm Y (crossed μ (complexHom f) a)).re = crossed μ f (haarForm X a).re := by
  apply HaarCrossedProduct.ext
  have h₁ := HaarComplexification.re_ae (α := Y.alg.action) μ (Complexify.form Y) (crossed μ (complexHom f) a)
  have h₂ := HaarCrossedProduct.coe_mapCoefficients (complexHom f).toHom.toNonUnitalAlgHom
    (continuous (complexHom f)) (complexHom f).equivariant a
  have h₃ := HaarCrossedProduct.coe_mapCoefficients f.toHom.toNonUnitalAlgHom
    (continuous f) f.equivariant (haarForm X a).re
  have h₄ := HaarComplexification.re_ae (α := X.alg.action) μ (Complexify.form X) a
  filter_upwards [h₁,h₂,h₃,h₄] with g he₁ he₂ he₃ he₄
  exact he₁.trans ((congrArg (Complexify.form Y).re he₂).trans
    ((complexHom_re f (a g)).trans ((congrArg f.toHom he₄.symm).trans he₃.symm)))

omit [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] in
private theorem haarComplexCrossed_im (a : GAlgebra.Crossed μ (Complexify.obj X).alg) :
    (haarForm Y (crossed μ (complexHom f) a)).im = crossed μ f (haarForm X a).im := by
  apply HaarCrossedProduct.ext
  have h₁ := HaarComplexification.im_ae (α := Y.alg.action) μ (Complexify.form Y) (crossed μ (complexHom f) a)
  have h₂ := HaarCrossedProduct.coe_mapCoefficients (complexHom f).toHom.toNonUnitalAlgHom
    (continuous (complexHom f)) (complexHom f).equivariant a
  have h₃ := HaarCrossedProduct.coe_mapCoefficients f.toHom.toNonUnitalAlgHom
    (continuous f) f.equivariant (haarForm X a).im
  have h₄ := HaarComplexification.im_ae (α := X.alg.action) μ (Complexify.form X) a
  filter_upwards [h₁,h₂,h₃,h₄] with g he₁ he₂ he₃ he₄
  exact he₁.trans ((congrArg (Complexify.form Y).im he₂).trans
    ((complexHom_im f (a g)).trans ((congrArg f.toHom he₄.symm).trans he₃.symm)))

private theorem bijective_of_square {A B C D : Type*}
    [AddZero A] [AddZero B] [AddZero C] [AddZero D]
    {p : A →+ B} {q : C →+ D} {e : A →+ C} {e' : B →+ D}
    (h : e'.comp p = q.comp e) (hp : Function.Bijective p) (he : Function.Bijective e)
    (he' : Function.Bijective e') : Function.Bijective q := by
  have hb : Function.Bijective (q.comp e) := h ▸ he'.comp hp
  exact (Function.Bijective.of_comp_iff q he).mp hb

local instance realReducedComplexMapsRealD : NeZero (BottData.d ℝ) := ⟨by decide⟩
local instance realReducedComplexMapsComplexD : NeZero (BottData.d ℂ) := ⟨by decide⟩

private theorem reducedComplexMap_square_apply (U W : Obj.{u} ℝ G)
    (f : EquivHom (canonicalRealObj U) (canonicalRealObj W))
    (x : reducedCarrier μ (Complexify.obj (canonicalRealObj U))) :
    let A := canonicalRealObj U
    let B := canonicalRealObj W
    reducedComplexHom B.alg.action μ (Complexify.form B) (Complexify.compat B)
        (reducedCrossed μ (complexHom f) x) =
      Cplx.map (regularReducedCrossed μ f)
        (reducedComplexHom A.alg.action μ (Complexify.form A) (Complexify.compat A) x) := by
  let X := canonicalRealObj U
  let Y := canonicalRealObj W
  let e := reducedComplexHom X.alg.action μ (Complexify.form X) (Complexify.compat X)
  let e' := reducedComplexHom Y.alg.action μ (Complexify.form Y) (Complexify.compat Y)
  let p := reducedCrossed μ (complexHom f)
  let q := Cplx.map (regularReducedCrossed μ f)
  have hp := continuous_reducedCrossed μ (complexHom f)
  have hq := Cplx.continuous_map _ (continuous_regularReducedCrossed μ f)
  have he := continuous_reducedComplexHom X.alg.action μ (Complexify.form X) (Complexify.compat X)
  have he' := continuous_reducedComplexHom Y.alg.action μ (Complexify.form Y) (Complexify.compat Y)
  have hDense (a : GAlgebra.Crossed μ (Complexify.obj X).alg) :
      e' (p (universalRegularHaarComparison (Complexify.obj X).alg.action μ a)) =
        q (e (universalRegularHaarComparison (Complexify.obj X).alg.action μ a)) := by
    have h₀ := reducedComplexHom_apply Y.alg.action μ (Complexify.form Y) (Complexify.compat Y)
      (crossed μ (complexHom f) a)
    have hl := (congrArg e' (universalReducedHaarMap_apply μ (complexHom f).toHom
      (complexHom f).equivariant a)).trans h₀
    have hr := congrArg q (reducedComplexHom_apply X.alg.action μ (Complexify.form X)
      (Complexify.compat X) a)
    refine hl.trans (Eq.trans ?_ hr.symm)
    apply Cplx.ext
    · change toReduced μ Y.alg (haarForm Y (crossed μ (complexHom f) a)).re =
        regularReducedCrossed μ f (toReduced μ X.alg (haarForm X a).re)
      exact (congrArg (toReduced μ Y.alg) (haarComplexCrossed_re μ f a)).trans
        (regularReducedCrossed_apply μ f (haarForm X a).re).symm
    · change toReduced μ Y.alg (haarForm Y (crossed μ (complexHom f) a)).im =
        regularReducedCrossed μ f (toReduced μ X.alg (haarForm X a).im)
      exact (congrArg (toReduced μ Y.alg) (haarComplexCrossed_im μ f a)).trans
        (regularReducedCrossed_apply μ f (haarForm X a).im).symm
  have hall := isClosed_property (denseRange_universalRegularHaarComparison (Complexify.obj X).alg.action μ)
    (isClosed_eq (he'.comp hp) (hq.comp he)) hDense x
  exact hall

private theorem real_K_bijective_of_square {R S A B : Type*}
    [NonUnitalNormedRing R] [NormedSpace ℝ R] [IsScalarTower ℝ R R] [SMulCommClass ℝ R R] [CompleteSpace R]
    [NonUnitalNormedRing S] [NormedSpace ℝ S] [IsScalarTower ℝ S S] [SMulCommClass ℝ S S] [CompleteSpace S]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : R →ₙₐ[ℝ] S) (hf : Continuous f) (p : A →ₙₐ[ℂ] B) (hp : Continuous p)
    (e : A →ₙₐ[ℂ] Cplx R) (e' : B →ₙₐ[ℂ] Cplx S)
    (he : Continuous e) (he' : Continuous e')
    (hE : IsEmbedding e) (hE' : IsEmbedding e') (hs : Function.Surjective e) (hs' : Function.Surjective e')
    (hSq : ∀ x, e' (p x) = Cplx.map f (e x))
    (h : ∀ j, Function.Bijective (nonUnitalKComparisonMap p hp j)) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap f hf j) := by
  apply KTheory.descent_bijective f hf _ j
  intro k
  have hq := Cplx.continuous_map f hf
  exact bijective_of_square (nonUnitalKComparisonMap_natural k p (Cplx.map f) e e' hp hq he he' (NonUnitalAlgHom.ext hSq))
    (h k) (nonUnitalKComparisonMap_bijective e hE hs he k)
    (nonUnitalKComparisonMap_bijective e' hE' hs' he' k)

private theorem canonical_real_regularReduced_K_bijective (U W : Obj.{u} ℝ G)
    (f : EquivHom (canonicalRealObj U) (canonicalRealObj W))
    (h : ∀ j, Function.Bijective (nonUnitalKComparisonMap (𝕜 := ℂ)
      («E» := reducedCarrier μ (Complexify.obj (canonicalRealObj U))) («R» := reducedCarrier μ (Complexify.obj (canonicalRealObj W)))
      (reducedCrossed μ (complexHom f)) (continuous_reducedCrossed μ (complexHom f)) j)) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap (𝕜 := ℝ) («E» := Reduced μ (canonicalRealObj U).alg) («R» := Reduced μ (canonicalRealObj W).alg)
      (regularReducedCrossed μ f) (continuous_regularReducedCrossed μ f) j) := by
  let X := canonicalRealObj U
  let Y := canonicalRealObj W
  let e := reducedComplexHom X.alg.action μ (Complexify.form X) (Complexify.compat X)
  let e' := reducedComplexHom Y.alg.action μ (Complexify.form Y) (Complexify.compat Y)
  let p := reducedCrossed μ (complexHom f)
  have hp := continuous_reducedCrossed μ (complexHom f)
  have he := continuous_reducedComplexHom X.alg.action μ (Complexify.form X) (Complexify.compat X)
  have he' := continuous_reducedComplexHom Y.alg.action μ (Complexify.form Y) (Complexify.compat Y)
  have hSq := reducedComplexMap_square_apply μ U W f
  have hE := (reducedComplexLinearEquiv X.alg.action μ (Complexify.form X) (Complexify.compat X)).toHomeomorph.isEmbedding
  have hE' := (reducedComplexLinearEquiv Y.alg.action μ (Complexify.form Y) (Complexify.compat Y)).toHomeomorph.isEmbedding
  have hs := (bijective_reducedComplexHom X.alg.action μ (Complexify.form X) (Complexify.compat X)).surjective
  have hs' := (bijective_reducedComplexHom Y.alg.action μ (Complexify.form Y) (Complexify.compat Y)).surjective
  let qR := regularReducedCrossed μ f
  have hqR := continuous_regularReducedCrossed μ f
  exact @real_K_bijective_of_square _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (realReducedComplexCarrier μ X) (realReducedComplexCarrier μ Y) qR hqR p hp e e' he he' hE hE' hs hs' hSq h j

theorem real_regularReduced_K_bijective
    (h : ∀ j, Function.Bijective (nonUnitalKComparisonMap (𝕜 := ℂ)
      («E» := reducedCarrier μ (Complexify.obj X)) («R» := reducedCarrier μ (Complexify.obj Y))
      (reducedCrossed μ (complexHom f)) (continuous_reducedCrossed μ (complexHom f)) j)) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap (𝕜 := ℝ) («E» := Reduced μ X.alg) («R» := Reduced μ Y.alg)
      (regularReducedCrossed μ f) (continuous_regularReducedCrossed μ f) j) := by
  obtain ⟨U,rfl⟩ : ∃ U, canonicalRealObj U = X := ⟨X,canonicalRealObj_eq X⟩
  obtain ⟨W,rfl⟩ : ∃ W, canonicalRealObj W = Y := ⟨Y,canonicalRealObj_eq Y⟩
  have hres := canonical_real_regularReduced_K_bijective μ U W f
  exact hres h j

end Bost.Criterion.Haar
