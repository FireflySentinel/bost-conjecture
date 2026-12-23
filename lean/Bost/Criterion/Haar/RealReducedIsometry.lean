module

public import Bost.Criterion.Haar.RealReducedFunctorBase
public import Bost.Criterion.Haar.RealReducedNorm
public import Bost.Criterion.Haar.ReducedExactCore
public import Bost.KK.Complexify.ClassMap
public import Bost.KK.Induction

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open KK Statement LocallyCompact Analytic KK.Complexify

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule
  GAlgebra.scalarTower GAlgebra.smulCommClass

set_option backward.isDefEq.respectTransparency false

variable {G : Type v} [Group G] [TopologicalSpace G]

def canonicalRealObj (X : Obj.{u} ℝ G) : Obj.{u} ℝ G where
  alg := realAlgebra X.alg.carrier X.alg.action
  admissible := (realAlgebra_eq X.alg).symm ▸ X.admissible
  continuous := X.continuous

theorem canonicalRealObj_eq (X : Obj.{u} ℝ G) : canonicalRealObj X = X := by
  have h : (canonicalRealObj X).alg = X.alg := realAlgebra_eq X.alg
  generalize canonicalRealObj X = Y at h ⊢
  cases X
  cases Y
  cases h
  rfl

variable [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {X Y : Obj.{u} ℝ G}

local instance complexifiedReducedOrder (X : Obj.{u} ℝ G) : PartialOrder (Complexify.obj X).alg.carrier :=
  CStarAlgebra.spectralOrder _

local instance complexifiedReducedStarOrder (X : Obj.{u} ℝ G) : StarOrderedRing (Complexify.obj X).alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

local notation "comparison" X:arg =>
  universalRegularHaarComparison (GAlgebra.action (Obj.alg (Complexify.obj X))) μ
local notation "includeReal" X:arg =>
  haarRealInclude (β := GAlgebra.action (Obj.alg (Complexify.obj X))) μ (Complexify.form X)

theorem norm_realReduced_include (X : Obj.{u} ℝ G) (Z : Obj.{u} ℂ G)
    (R : KK.Existence.RealForm X.alg.carrier Z.alg.carrier)
    (hc : IsCompat (asData R) X.alg.action Z.alg.action)
    (a : GAlgebra.Crossed μ X.alg) :
    ‖toReduced μ X.alg a‖ =
      ‖universalRegularHaarComparison Z.alg.action μ (haarRealInclude (β := Z.alg.action) μ R a)‖ := by
  let : PartialOrder Z.alg.carrier := CStarAlgebra.spectralOrder _
  let : StarOrderedRing Z.alg.carrier := CStarAlgebra.spectralOrderedRing _
  obtain ⟨U,rfl⟩ : ∃ U, canonicalRealObj U = X := ⟨X,canonicalRealObj_eq X⟩
  let X := canonicalRealObj U
  have h₁ := reduced_realInclude_norm_le X.alg.action μ R hc a
  have h₂ := reduced_complex_re_norm_le X.alg.action μ R hc
    (haarRealInclude (β := Z.alg.action) μ R a)
  rw [haarRealInclude_re] at h₂
  exact le_antisymm h₂ h₁

private theorem norm_regularRealToReduced (X : Obj.{u} ℝ G) (a : GAlgebra.Crossed μ X.alg) :
    ‖toReduced μ X.alg a‖ = ‖(comparison X) ((includeReal X) a)‖ :=
  norm_realReduced_include μ X (Complexify.obj X) (Complexify.form X) (Complexify.compat X) a

omit [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] in
private theorem includeReal_crossed (f : EquivHom X Y) (a : GAlgebra.Crossed μ X.alg) :
    crossed μ (complexHom f) ((includeReal X) a) = (includeReal Y) (crossed μ f a) := by
  apply HaarCrossedProduct.ext
  have h₁ := HaarCrossedProduct.coe_mapCoefficients (complexHom f).toHom.toNonUnitalAlgHom
    (continuous (complexHom f)) (complexHom f).equivariant ((includeReal X) a)
  have h₂ := haarRealInclude_ae (β := (Complexify.obj X).alg.action) μ (Complexify.form X) a
  have h₃ := haarRealInclude_ae (β := (Complexify.obj Y).alg.action) μ (Complexify.form Y) (crossed μ f a)
  have h₄ := HaarCrossedProduct.coe_mapCoefficients f.toHom.toNonUnitalAlgHom
    (continuous f) f.equivariant a
  filter_upwards [h₁,h₂,h₃,h₄] with g he₁ he₂ he₃ he₄
  exact he₁.trans ((congrArg (complexHom f).toHom he₂).trans
    ((complexHom_ι f (a g)).trans ((congrArg (Complexify.form Y).ι he₄.symm).trans he₃.symm)))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem injective_complexHom (f : EquivHom X Y) (hf : Function.Injective f.toHom) :
    Function.Injective (complexHom f).toHom := by
  intro a b h
  have hr := hf ((complexHom_re f a).symm.trans
    ((congrArg (Complexify.form Y).re h).trans (complexHom_re f b)))
  have hi := hf ((complexHom_im f a).symm.trans
    ((congrArg (Complexify.form Y).im h).trans (complexHom_im f b)))
  rw [← (Complexify.form X).decompose a, ← (Complexify.form X).decompose b, hr, hi]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem real_equivHom_norm_of_injective (f : EquivHom X Y) (hf : Function.Injective f.toHom)
    (a : X.alg.carrier) : ‖f.toHom a‖ = ‖a‖ := by
  have h := NonUnitalStarAlgHom.norm_map (complexHom f).toHom (injective_complexHom f hf)
    ((Complexify.form X).ι a)
  rw [complexHom_ι, (Complexify.form Y).norm_ι, (Complexify.form X).norm_ι] at h
  exact h

theorem norm_regularReducedCrossed_of_injective (f : EquivHom X Y) (hf : Function.Injective f.toHom)
    (x : Reduced μ X.alg) : ‖regularReducedCrossed μ f x‖ = ‖x‖ := by
  apply isClosed_property (denseRange_toReduced μ X.alg)
    (isClosed_eq (continuous_regularReducedCrossed μ f).norm continuous_norm)
  intro a
  let F := complexHom f
  let A := (includeReal X) a
  have hMap : universalReducedHaarMap μ F.toHom F.equivariant ((comparison X) A) =
      (comparison Y) ((includeReal Y) (crossed μ f a)) :=
    (universalReducedHaarMap_apply μ F.toHom F.equivariant A).trans
      (congrArg (comparison Y) (includeReal_crossed μ f a))
  exact (congrArg norm (regularReducedCrossed_apply μ f a)).trans
    ((norm_regularRealToReduced μ Y (crossed μ f a)).trans
      ((congrArg norm hMap).symm.trans
        ((norm_universalReducedHaarMap_of_injective μ F.toHom F.equivariant
          (injective_complexHom f hf) ((comparison X) A)).trans
            (norm_regularRealToReduced μ X a).symm)))

theorem isometry_regularReducedCrossed (f : EquivHom X Y) (hf : Function.Injective f.toHom) :
    Isometry (regularReducedCrossed μ f) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_regularReducedCrossed_of_injective μ f hf)

end Bost.Criterion.Haar
