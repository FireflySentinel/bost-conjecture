module

public import Bost.Criterion.Haar.ReducedCornerModel

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {α : IsometricAction ℂ G A} {β β₀ : IsometricAction ℂ G B} {γ γ₀ : IsometricAction ℂ G C}
  [α.StronglyContinuous] [β.StronglyContinuous] [β₀.StronglyContinuous]
  [γ.StronglyContinuous] [γ₀.StronglyContinuous]
  [α.PreservesStar] [β.PreservesStar] [β₀.PreservesStar] [γ.PreservesStar] [γ₀.PreservesStar]
  {U : CoefficientUntwisting β β₀} {T : CoefficientUntwisting γ γ₀}
  {ι κ : Type*} {F : MatrixFamily ℂ A B ι} {D : MatrixFamily ℂ A C κ}
  {hF : ∀ i j g a, F.includeEntry i j (α g a) = β₀ g (F.includeEntry i j a)}
  {hD : ∀ i j g a, D.includeEntry i j (α g a) = γ₀ g (D.includeEntry i j a)}
  (e : ReducedUntwistingResult μ U) (R : ReducedCrossedFamilyData α β₀ μ F hF) (p : ι)
  (d : ReducedUntwistingResult μ T) (S : ReducedCrossedFamilyData α γ₀ μ D hD) (q : κ)
  (f : B →⋆ₙₐ[ℂ] C) (hf : ∀ g a, f (β g a) = γ g (f a))

set_option Elab.async false

local notation "Aᵣ" => (UniversalReducedHaarCrossedProduct α μ)
local notation "Bᵣ" => (UniversalReducedHaarCrossedProduct β μ)
local notation "Cᵣ" => (UniversalReducedHaarCrossedProduct γ μ)
local notation "B₀ᵣ" => (UniversalReducedHaarCrossedProduct β₀ μ)
local notation "C₀ᵣ" => (UniversalReducedHaarCrossedProduct γ₀ μ)
local instance reducedModelInclusionACStar : NonUnitalCStarAlgebra Aᵣ := universalReducedHaarCStarAlgebra α μ
local instance reducedModelInclusionBCStar : NonUnitalCStarAlgebra Bᵣ := universalReducedHaarCStarAlgebra β μ
local instance reducedModelInclusionCCStar : NonUnitalCStarAlgebra Cᵣ := universalReducedHaarCStarAlgebra γ μ
local instance reducedModelInclusionB₀CStar : NonUnitalCStarAlgebra B₀ᵣ := universalReducedHaarCStarAlgebra β₀ μ
local instance reducedModelInclusionC₀CStar : NonUnitalCStarAlgebra C₀ᵣ := universalReducedHaarCStarAlgebra γ₀ μ

local notation "fᵣ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (universalReducedHaarMap μ f hf)
local notation "r" => reducedCornerEntry μ e R p
local notation "s" => reducedCornerEntry μ d S q

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder C] [StarOrderedRing C] in
theorem reducedModelInclusion_diagram
    (h : ∀ g a, f (U.symm.transform g (F.includeEntry p p a)) = T.symm.transform g (D.includeEntry q q a)) :
    (fᵣ).comp (r) = (s) := by
  apply denseComposite_eq (L := HaarCrossedProduct α μ) (A := Aᵣ) (B := Bᵣ) (C := Cᵣ)
    (r) (fᵣ) (s) (continuous_reducedCornerEntry μ e R p)
    (continuous_universalReducedHaarMap μ f hf) (continuous_reducedCornerEntry μ d S q)
    (universalRegularHaarComparison α μ) (denseRange_universalRegularHaarComparison α μ)
  intro a
  change universalReducedHaarMap μ f hf ((r) (universalRegularHaarComparison α μ a)) =
    (s) (universalRegularHaarComparison α μ a)
  let x := entry α β μ β₀ U F p hF a
  let y := entry α γ μ γ₀ T D q hD a
  have hx := reducedCornerEntry_apply μ e R p a
  have hy := reducedCornerEntry_apply μ d S q a
  have hu := universalReducedHaarMap_apply μ f hf x
  have hm : mapCoefficients (μ := μ) f.toNonUnitalAlgHom (continuous_nonUnitalCStarHom f) hf x = y := by
    apply HaarCrossedProduct.ext
    refine (coe_mapCoefficients (μ := μ) f.toNonUnitalAlgHom (continuous_nonUnitalCStarHom f) hf x).trans ?_
    refine Filter.EventuallyEq.trans ?_ (entry_eval α γ μ γ₀ T D q hD a).symm
    filter_upwards [entry_eval α β μ β₀ U F p hF a] with g hg
    exact (congrArg f hg).trans (h g (a g))
  exact (congrArg (universalReducedHaarMap μ f hf) hx).trans
    (hu.trans ((congrArg (universalRegularHaarComparison γ μ) hm).trans hy.symm))

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

abbrev reducedModelInclusion_K_bijective
    (h : ∀ g a, f (U.symm.transform g (F.includeEntry p p a)) = T.symm.transform g (D.includeEntry q q a))
    (j : ℤ) :=
  matrixCornerInclusion_KBijective (X := Aᵣ) (Y := B₀ᵣ) (Z := Bᵣ) (Y' := C₀ᵣ) (Z' := Cᵣ)
    R.family e.equiv p R.spans S.family d.equiv q S.spans (fᵣ)
    (reducedModelInclusion_diagram μ e R p d S q f hf h) j

end Bost.Criterion.Haar
