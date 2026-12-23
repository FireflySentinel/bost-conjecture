module

public import Bost.Criterion.Haar.ReducedCornerModelBase
public import Bost.Criterion.Haar.ReducedStabilityAlgebra
public import Bost.LocallyCompact.HaarReducedFunctoriality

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
local instance reducedCornerKACStar : NonUnitalCStarAlgebra Aᵣ := universalReducedHaarCStarAlgebra α μ
local instance reducedCornerKBCStar : NonUnitalCStarAlgebra Bᵣ := universalReducedHaarCStarAlgebra β μ
local instance reducedCornerKB₀CStar : NonUnitalCStarAlgebra B₀ᵣ := universalReducedHaarCStarAlgebra β₀ μ

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

variable (f : A →⋆ₙₐ[ℂ] B) (hf : ∀ g a, f (α g a) = β g (f a))

omit [BottData ℂ] [NeZero (BottData.d ℂ)] [PartialOrder B] [StarOrderedRing B] in
theorem reducedModelFixed_diagram (h : ∀ g a, U.transform g (f a) = F.includeEntry p p a) :
    (isometricStarForward e.equiv).comp (universalReducedHaarMap μ f hf).toNonUnitalAlgHom =
      R.family.atCorner p := by
  apply denseComposite_eq (L := HaarCrossedProduct α μ) (A := Aᵣ) (B := Bᵣ) (C := B₀ᵣ)
    (universalReducedHaarMap μ f hf).toNonUnitalAlgHom
    (isometricStarForward e.equiv) (R.family.atCorner p)
    (continuous_universalReducedHaarMap μ f hf) (continuous_isometricStarForward e.equiv)
    (R.family.continuous_atCorner p) (universalRegularHaarComparison α μ)
    (denseRange_universalRegularHaarComparison α μ)
  intro a
  change e.equiv.toLinearIsometryEquiv (universalReducedHaarMap μ f hf (universalRegularHaarComparison α μ a)) =
    R.family.includeEntry p p (universalRegularHaarComparison α μ a)
  let v := mapCoefficients (μ := μ) f.toNonUnitalAlgHom (continuous_nonUnitalCStarHom f) hf a
  have h₁ := congrArg e.equiv.toLinearIsometryEquiv (universalReducedHaarMap_apply μ f hf a)
  have h₂ := e.apply_dense v
  have h₃ := congrArg (universalRegularHaarComparison β₀ μ) (DFunLike.congr_fun
    (untwist_corner α β μ β₀ U F p hF f.toNonUnitalAlgHom (continuous_nonUnitalCStarHom f) hf h) a)
  exact h₁.trans (h₂.trans (h₃.trans (R.include_comparison p p a).symm))

abbrev reducedModelFixed_K_bijective (h : ∀ g a, U.transform g (f a) = F.includeEntry p p a) (j : ℤ) :=
  matrixFixedCorner_KBijective (X := Aᵣ) (Y := B₀ᵣ) (Z := Bᵣ) R.family e.equiv p R.spans
    (universalReducedHaarMap μ f hf).toNonUnitalAlgHom (reducedModelFixed_diagram μ e R p f hf h) j

end Bost.Criterion.Haar
