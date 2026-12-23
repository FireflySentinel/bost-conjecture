module

public import Bost.Criterion.Haar.ReducedUntwistResult
public import Bost.Criterion.Haar.ReducedUntwistK
public import Bost.Criterion.Haar.ReducedMatrixAssembly
public import Bost.Criterion.Haar.Inclusion

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {α : IsometricAction ℂ G A} {β β₀ : IsometricAction ℂ G B}
  [α.StronglyContinuous] [β.StronglyContinuous] [β₀.StronglyContinuous]
  [α.PreservesStar] [β.PreservesStar] [β₀.PreservesStar]
  {U : CoefficientUntwisting β β₀} {ι : Type*} {F : MatrixFamily ℂ A B ι}
  {hF : ∀ i j g a, F.includeEntry i j (α g a) = β₀ g (F.includeEntry i j a)}
  (e : ReducedUntwistingResult μ U) (R : ReducedCrossedFamilyData α β₀ μ F hF) (p : ι)

set_option Elab.async false

local notation "Aᵣ" => (UniversalReducedHaarCrossedProduct α μ)
local notation "Bᵣ" => (UniversalReducedHaarCrossedProduct β μ)
local notation "B₀ᵣ" => (UniversalReducedHaarCrossedProduct β₀ μ)
local instance reducedModelACStar : NonUnitalCStarAlgebra Aᵣ := universalReducedHaarCStarAlgebra α μ
local instance reducedModelBCStar : NonUnitalCStarAlgebra Bᵣ := universalReducedHaarCStarAlgebra β μ
local instance reducedModelB₀CStar : NonUnitalCStarAlgebra B₀ᵣ := universalReducedHaarCStarAlgebra β₀ μ

def reducedCornerEntry : Aᵣ →ₙₐ[ℂ] Bᵣ := by
  let corner : Aᵣ →ₙₐ[ℂ] B₀ᵣ := R.family.atCorner p
  let untwist : B₀ᵣ →ₙₐ[ℂ] Bᵣ := isometricStarBackward e.equiv
  exact untwist.comp corner

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
theorem continuous_reducedCornerEntry : Continuous (reducedCornerEntry μ e R p) :=
  (continuous_isometricStarBackward e.equiv).comp (R.family.continuous_atCorner p)

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
theorem reducedCornerEntry_apply (a : HaarCrossedProduct α μ) :
    reducedCornerEntry μ e R p (universalRegularHaarComparison α μ a) =
      universalRegularHaarComparison β μ (entry α β μ β₀ U F p hF a) := by
  change e.equiv.toLinearIsometryEquiv.symm (R.family.includeEntry p p (universalRegularHaarComparison α μ a)) = _
  exact (congrArg e.equiv.toLinearIsometryEquiv.symm (R.include_comparison p p a)).trans (e.inv_apply_dense _)

end Bost.Criterion.Haar
