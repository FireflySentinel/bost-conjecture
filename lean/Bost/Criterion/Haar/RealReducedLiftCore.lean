module

public import Bost.Criterion.Haar.RealReducedCone
public import Bost.Criterion.Haar.RealReducedSplitExact
public import Bost.Criterion.Haar.RealReducedStability
public import Bost.BottInst

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.nonUnitalKComparisonMap HomotopyGroup.commGroup

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open KK Statement Analytic

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
local instance realReducedLiftRealD : NeZero (BottData.d ℝ) := ⟨by decide⟩
local instance realReducedLiftRealC : NeZero (BottData.c ℝ) := ⟨by decide⟩

noncomputable def realReducedLift (j : ℤ) : Obj.{u} ℝ G ⥤ AddCommGrpCat.{max (u + 1) v} :=
  meyerLift (regularReducedFunctor μ j) (regularReducedHomotopyInvariant μ j)
    (realRegularReducedStable μ j) (realRegularReducedSplitExact μ j)

instance realReducedLift_additive (j : ℤ) : (realReducedLift.{u,v} μ j).Additive :=
  meyerLift_additive _ _ _ _

omit [MeasurableSpace G] [BorelSpace G] in
private theorem meyerLift_ofHom_image (F : StarObj.{u} ℝ G ⥤ AddCommGrpCat.{w})
    (hH : HomotopyInvariant F) (hS : Stable F) (hE : SplitExact F) {X Y : Obj.{u} ℝ G}
    (f : EquivHom X Y) : (meyerLift F hH hS hE).map (ofHom f) = image F f :=
  meyerLift_map_ofHom F hH hS hE (X := X) (Y := Y) f

theorem realReducedLift_hom (j : ℤ) {X Y : Obj.{u} ℝ G} (f : EquivHom X Y) :
    (realReducedLift μ j).map (ofHom f) = image (regularReducedFunctor μ j) f :=
  meyerLift_ofHom_image _ _ _ _ f

theorem realReducedLift_cone_exact (j : ℤ) : ConeExact (realReducedLift.{u,v} μ j) := by
  intro A B f
  rw [realReducedLift_hom, realReducedLift_hom]
  exact real_reduced_cone_exact μ j f

end Bost.Criterion.Haar
