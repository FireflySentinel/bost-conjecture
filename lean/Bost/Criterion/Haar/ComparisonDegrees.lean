module

public import Bost.Criterion.Haar.ReducedSuspensionShift
public import Bost.KTheory.HaarCubeSuspension
public import Bost.KK.Induction
public import Bost.KK.Suspension
public import Bost.LocallyCompact.UniversalReducedComparisonIff

@[expose] public noncomputable section

attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK

open MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic KK KTheory LocallyCompact Statement

universe u v


private theorem bijective_iff_of_comparison_square {X Y U V : Type*}
    [AddZero X] [AddZero Y] [AddZero U] [AddZero V]
    {a : X →+ Y} {b : U →+ V} {u : X →+ U} {v : Y →+ V}
    (h : v.comp a = b.comp u) (hu : Function.Bijective u) (hv : Function.Bijective v) :
    Function.Bijective a ↔ Function.Bijective b := by
  calc
    Function.Bijective a ↔ Function.Bijective (v.comp a) := (Function.Bijective.of_comp_iff' hv a).symm
    _ ↔ Function.Bijective (b.comp u) := by rw [h]
    _ ↔ Function.Bijective b := Function.Bijective.of_comp_iff b hu

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

private theorem reducedComparison_bijective_susp_iff_core {A : Type u} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar] (j : ℤ) :
    Function.Bijective (universalRegularHaarComparisonK (suspensionAction α 1) μ j) ↔
      Function.Bijective (universalRegularHaarComparisonK α μ (j+1)) := by
  have hs := reducedHaarShift_comparison α μ j
  have hL₀ := shiftMap_bijective j (haarCubeComparison α μ 1) (continuous_haarCubeComparison α μ 1)
  have hL₁ := haarCubeK_bijective α μ 1 j
  have hR := reducedHaarShift_bijective α μ j
  have z := bijective_iff_of_comparison_square hs (hL₀ hL₁) hR
  have h₁ := universalRegularHaarComparisonK_bijective_iff (suspensionAction α 1) μ j
  have h₂ := universalRegularHaarComparisonK_bijective_iff α μ (j+1)
  have h₃ := h₁.trans z
  exact h₃.trans h₂.symm

theorem reducedComparison_bijective_susp_iff (X : Obj.{u} ℂ G) (j : ℤ) :
    Function.Bijective (universalRegularHaarComparisonK X.susp.alg.action μ j) ↔
      Function.Bijective (universalRegularHaarComparisonK X.alg.action μ (j+1)) :=
  reducedComparison_bijective_susp_iff_core μ X.alg.action j

end Bost.Criterion.Haar
