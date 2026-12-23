module
public import Bost.Criterion.Haar.ReducedMatrixCore
public import Bost.Criterion.Haar.ReducedMatrixSandwich
public import Bost.Criterion.Haar.CrossedMatrix
public import Bost.LocallyCompact.UniversalReducedComparisonK
@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
namespace Bost.Criterion.Haar
open Analytic LocallyCompact
section Completion
variable {A B C D ι : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B]
  [NonUnitalNormedRing C] [NormedSpace ℂ C]
  [NonUnitalNormedRing D] [NormedSpace ℂ D]
  (F : MatrixFamily ℂ A B ι) (e : A →ₙₐ[ℂ] C) (f : B →ₙₐ[ℂ] D)

structure CompletedMatrixFamilyData where
  family : MatrixFamily ℂ C D ι
  include_comparison : ∀ i j a, family.includeEntry i j (e a) = f (F.includeEntry i j a)
  spans : family.Spans

variable [CompleteSpace C] [CompleteSpace D]
  (he : DenseRange e) (hf : DenseRange f)
  (hI : ∀ i j, ∃ K : ℝ, ∀ a, ‖f (F.includeEntry i j a)‖ ≤ K * ‖e a‖)
  (hE : ∀ i j, ∃ K : ℝ, ∀ b, ‖e (F.extract i j b)‖ ≤ K * ‖f b‖)

def completedMatrixFamilyData (hc : Continuous f) (hF : F.Spans) :
    CompletedMatrixFamilyData F e f where
  family := F.completionFamily e f he hf hI hE
  include_comparison := F.completionInclude_apply e f he hI
  spans := F.completionFamily_spans e f he hf hI hE hc hF

end Completion

variable {G A B H ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
  (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B)
  [α.StronglyContinuous] [β.StronglyContinuous] [α.PreservesStar] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (F : MatrixFamily ℂ A B ι)
  (he : ∀ i j g a, F.includeEntry i j (α g a) = β g (F.includeEntry i j a))
  (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))
  (hρ : Function.Injective ρ) (hσ : Function.Injective σ)
  (U W U' W' : ι → H →L[ℂ] H)
  (hI : ∀ i j g a, σ (β g (F.includeEntry i j a)) = U i * ρ (α g a) * W j)
  (hE : ∀ i j g a, ρ (α g (F.extract i j a)) = U' i * σ (β g a) * W' j)
local notation "Aᵣ" => UniversalReducedHaarCrossedProduct α μ
local notation "Bᵣ" => UniversalReducedHaarCrossedProduct β μ
local instance assemblyReducedA : NonUnitalCStarAlgebra Aᵣ := universalReducedHaarCStarAlgebra α μ
local instance assemblyReducedB : NonUnitalCStarAlgebra Bᵣ := universalReducedHaarCStarAlgebra β μ
local instance (priority := 2000) assemblyRingA : NonUnitalNormedRing Aᵣ := (@NonUnitalCStarAlgebra.toNonUnitalNormedRing _ (universalReducedHaarCStarAlgebra α μ))
local instance (priority := 2000) assemblySpaceA : NormedSpace ℂ Aᵣ :=
  @NonUnitalCStarAlgebra.toNormedSpace _ (universalReducedHaarCStarAlgebra α μ)
local instance (priority := 2000) assemblyAddA : NormedAddCommGroup Aᵣ :=
  @NonUnitalNormedRing.toNormedAddCommGroup _ (@NonUnitalCStarAlgebra.toNonUnitalNormedRing _ (universalReducedHaarCStarAlgebra α μ))
local instance (priority := 2000) assemblySemiringA : NonUnitalNonAssocSemiring Aᵣ :=
  @NonUnitalSemiring.toNonUnitalNonAssocSemiring _
    (@NonUnitalRing.toNonUnitalSemiring _ (@NonUnitalNormedRing.toNonUnitalRing _ (@NonUnitalCStarAlgebra.toNonUnitalNormedRing _ (universalReducedHaarCStarAlgebra α μ))))
local instance (priority := 2000) assemblyRingB : NonUnitalNormedRing Bᵣ := (@NonUnitalCStarAlgebra.toNonUnitalNormedRing _ (universalReducedHaarCStarAlgebra β μ))
local instance (priority := 2000) assemblySpaceB : NormedSpace ℂ Bᵣ :=
  @NonUnitalCStarAlgebra.toNormedSpace _ (universalReducedHaarCStarAlgebra β μ)
local instance (priority := 2000) assemblyAddB : NormedAddCommGroup Bᵣ :=
  @NonUnitalNormedRing.toNormedAddCommGroup _ (@NonUnitalCStarAlgebra.toNonUnitalNormedRing _ (universalReducedHaarCStarAlgebra β μ))
local instance (priority := 2000) assemblySemiringB : NonUnitalNonAssocSemiring Bᵣ :=
  @NonUnitalSemiring.toNonUnitalNonAssocSemiring _
    (@NonUnitalRing.toNonUnitalSemiring _ (@NonUnitalNormedRing.toNonUnitalRing _ (@NonUnitalCStarAlgebra.toNonUnitalNormedRing _ (universalReducedHaarCStarAlgebra β μ))))
local notation "e" => NonUnitalStarAlgHom.toNonUnitalAlgHom (universalRegularHaarComparison α μ)
local notation "f" => NonUnitalStarAlgHom.toNonUnitalAlgHom (universalRegularHaarComparison β μ)
local notation "F₁" => F.crossedFamily α β μ he

include hρ hσ hI in
theorem reducedCrossedInclude_bound (i j : ι) :
    ∃ C : ℝ, ∀ a, ‖f ((F₁).includeEntry i j a)‖ ≤ C * ‖e a‖ :=
  ⟨‖(U i).compLpL 2 μ‖*‖(W j).compLpL 2 μ‖, fun a =>
    norm_reduced_pointwise α β μ ρ σ (F.includeEntry i j) (U i) (W j) (hI i j) hρ hσ a⟩

include hρ hσ hE in
theorem reducedCrossedExtract_bound (i j : ι) :
    ∃ C : ℝ, ∀ a, ‖e ((F₁).extract i j a)‖ ≤ C * ‖f a‖ :=
  ⟨‖(U' i).compLpL 2 μ‖*‖(W' j).compLpL 2 μ‖, fun a =>
    norm_reduced_pointwise β α μ σ ρ (F.extract i j) (U' i) (W' j) (hE i j) hσ hρ a⟩

abbrev ReducedCrossedFamilyData := CompletedMatrixFamilyData (F₁) e f

def reducedCrossedFamilyData (hF : F.Spans) : ReducedCrossedFamilyData α β μ F he := by
  have result := completedMatrixFamilyData (F₁) e f
    (denseRange_universalRegularHaarComparison α μ)
    (denseRange_universalRegularHaarComparison β μ)
    (reducedCrossedInclude_bound α β μ F he ρ σ hρ hσ U W hI)
    (reducedCrossedExtract_bound α β μ F he ρ σ hρ hσ U' W' hE)
    (continuous_universalRegularHaarComparison β μ) (F.crossed_spans α β μ he hF)
  exact result

end Bost.Criterion.Haar
