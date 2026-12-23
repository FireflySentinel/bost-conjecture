module

public import Bost.Criterion.Haar.KSuspension
public import Bost.KTheory.ReducedHaarCube

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped unitInterval ZeroAtInfty

namespace Bost.Criterion.Haar

open Analytic LocallyCompact KTheory Statement

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

set_option Elab.async false

local notation "τ" => Statement.suspensionAction α 1
local notation "q" => NonUnitalStarAlgHom.toNonUnitalAlgHom (universalRegularHaarComparison α μ)
local notation "qS" => NonUnitalStarAlgHom.toNonUnitalAlgHom (universalRegularHaarComparison τ μ)
local notation "R" => (UniversalReducedHaarCrossedProduct α μ)
local notation "S" => (UniversalReducedHaarCrossedProduct (τ) μ)

local notation "L" => HaarCrossedProduct α μ
local notation "L₁" => HaarCrossedProduct (τ) μ
local instance reducedShiftFiberCStar : NonUnitalCStarAlgebra R := universalReducedHaarCStarAlgebra α μ
local instance reducedShiftSuspensionCStar : NonUnitalCStarAlgebra S := universalReducedHaarCStarAlgebra (τ) μ

abbrev reducedHaarShift_bijective (j : ℤ) :=
  shiftMap_bijective_of_isometry (𝕜 := ℂ) (A := R) (P := S) j (reducedHaarCubeComparison α μ)
    (isometry_reducedHaarCubeComparison α μ) (surjective_reducedHaarCubeComparison α μ)

omit [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] in
theorem reducedHaarCube_square :
    (reducedHaarCubeComparison α μ).comp (qS) =
      (suspensionMap (q) (continuous_universalRegularHaarComparison α μ) 1).comp (haarCubeComparison α μ 1) :=
  NonUnitalAlgHom.ext (reducedHaarCubeComparison_apply α μ)

abbrev reducedHaarShift_comparison (j : ℤ) :=
  shiftMap_natural (𝕜 := ℂ) (A := L) (B := R) (P := L₁) (Q := S) j (q) (qS)
    (haarCubeComparison α μ 1) (reducedHaarCubeComparison α μ)
    (continuous_universalRegularHaarComparison α μ) (continuous_universalRegularHaarComparison (τ) μ)
    (continuous_haarCubeComparison α μ 1) (isometry_reducedHaarCubeComparison α μ).continuous
    (reducedHaarCube_square α μ)

end Bost.Criterion.Haar
