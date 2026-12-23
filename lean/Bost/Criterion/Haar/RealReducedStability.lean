module

public import Bost.Criterion.Haar.RealReducedComplexMaps
public import Bost.Criterion.Haar.ReducedLift
public import Bost.Criterion.Universal.Morita
public import Bost.Criterion.Universal.StabilizationCornerIso
public import Bost.KK.Complexify.ClassFunctor
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.nonUnitalKComparisonMap HomotopyGroup.commGroup

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance realReducedStabilityRealD : NeZero (BottData.d ℝ) := ⟨by decide⟩
local instance realReducedStabilityComplexD : NeZero (BottData.d ℂ) := ⟨by decide⟩
local instance realReducedStabilityComplexC : NeZero (BottData.c ℂ) := ⟨by decide⟩

omit [MeasurableSpace G] [BorelSpace G] in
private theorem complexHom_isIso {X Y : Obj.{u} ℝ G} (f : EquivHom X Y)
    [IsIso (ofHom f)] : IsIso (ofHom (Complexify.complexHom f)) := by
  rw [← Complexify.classMap_ofHom]
  refine ⟨⟨Complexify.classMap (inv (ofHom f)), ?_, ?_⟩⟩
  · rw [← Complexify.classMap_comp, IsIso.hom_inv_id, Complexify.classMap_id]
  · rw [← Complexify.classMap_comp, IsIso.inv_hom_id, Complexify.classMap_id]

private theorem complex_regularReduced_bijective_of_kk {X Y : Obj.{u} ℝ G} (f : EquivHom X Y)
    [IsIso (ofHom f)] (j : ℤ) : Function.Bijective ((reducedFunctor μ j).map
      (X := Complexify.obj X) (Y := Complexify.obj Y) (Complexify.complexHom f)) := by
  let : IsIso (ofHom (Complexify.complexHom f)) := complexHom_isIso f
  have h : IsIso ((reducedLift μ j).map (ofHom (Complexify.complexHom f))) := inferInstance
  rw [reducedLift_hom] at h
  exact (ConcreteCategory.isIso_iff_bijective _).mp h

theorem real_regularReduced_map_isIso_of_kk {X Y : Obj.{u} ℝ G} (f : EquivHom X Y)
    [IsIso (ofHom f)] (j : ℤ) : IsIso ((regularReducedFunctor μ j).map (X := X) (Y := Y) f) := by
  have hc := complex_regularReduced_bijective_of_kk μ f
  let p := image (regularReducedFunctor μ j) f
  have he := (ConcreteCategory.isIso_iff_bijective p).mpr
  have hk := real_regularReduced_K_bijective μ f
  exact he (hk hc j)

theorem real_regularReduced_fixedCorner_isIso (j : ℤ) (V : GHilbertSpace ℝ G)
    (X : StarObj.{u} ℝ G) (hV : ∀ g, V.U g V.unit = V.unit) :
    IsIso ((regularReducedFunctor μ j).map (stabilizationCorner V X hV)) := by
  let : IsIso (ofHom (stabilizationCorner V X hV)) :=
    (stabilizationData V (X : Obj.{u} ℝ G) hV).corner_isIso
  exact real_regularReduced_map_isIso_of_kk μ (stabilizationCorner V X hV) j

theorem realRegularReducedStable (j : ℤ) : Stable (regularReducedFunctor.{u,v} (𝕜 := ℝ) μ j) := by
  refine ⟨real_regularReduced_fixedCorner_isIso μ j, ?_⟩
  intro V W X f hf
  let : IsIso (ofHom f) := stabilization_isCorner_kk_iso V W X f hf
  exact real_regularReduced_map_isIso_of_kk μ f j

end Bost.Criterion.Haar
