module

public import Bost.LocallyCompact.UniversalReducedComparisonK
public import Bost.Analytic.NonUnitalKFunctoriality

@[expose] public noncomputable section

attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK

open MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

open Analytic

section Transport

variable {E D : Type*}
    [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
    [NonUnitalCStarAlgebra D] (S : NonUnitalStarSubalgebra ℂ D) (hS : IsClosed (S : Set D))
    [BottData ℂ] [NeZero (BottData.d ℂ)]

theorem subalgebraComparisonK_bijective_iff_star (f : E →ₙₐ[ℂ] ↥S.toNonUnitalSubalgebra)
    (hf : Continuous f) (j : ℤ) :
    letI := closedSubalgebraCStar S hS
    ∀ (a : E →ₙₐ[ℂ] ↥S) (ha : Continuous a), (∀ x, (a x : D) = f x) →
    (Function.Bijective (subalgebraComparisonK S.toNonUnitalSubalgebra f hf j) ↔
      Function.Bijective (nonUnitalKComparisonMap a ha j)) := by
  let := closedSubalgebraCStar S hS
  intro a ha h
  have he : a = f := NonUnitalAlgHom.ext fun x => Subtype.ext (h x)
  subst he
  exact Iff.rfl

end Transport

variable {A G : Type*} [NonUnitalCStarAlgebra A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    [BottData ℂ] [NeZero (BottData.d ℂ)]

section Regular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    (ρ : A →ₙₐ[ℂ] (H →L[ℂ] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖) (hstar : ∀ a, ρ (star a) = star (ρ a))

theorem regularHaarComparisonK_bijective_iff (j : ℤ) :
    letI := closedSubalgebraCStar (reducedHaarStarSubalgebra α μ ρ hρ hstar) isClosed_closure
    ∀ (ha : Continuous (regularHaarStarComparison α μ ρ hρ hstar).toNonUnitalAlgHom),
    Function.Bijective (regularHaarComparisonK α μ ρ hρ j) ↔
      Function.Bijective (nonUnitalKComparisonMap
        (regularHaarStarComparison α μ ρ hρ hstar).toNonUnitalAlgHom ha j) := by
  let := closedSubalgebraCStar (reducedHaarStarSubalgebra α μ ρ hρ hstar) isClosed_closure
  intro ha
  have h := subalgebraComparisonK_bijective_iff_star
    (D := HaarL2 (H := H) μ →L[ℂ] HaarL2 (H := H) μ) (E := HaarCrossedProduct α μ)
    (reducedHaarStarSubalgebra α μ ρ hρ hstar) isClosed_closure
    (regularHaarComparison α μ ρ hρ) (continuous_regularHaarComparison α μ ρ hρ) j _ ha
    fun _ => rfl
  refine Iff.trans ?_ h
  exact Iff.rfl

end Regular

theorem universalRegularHaarComparisonK_bijective_iff (j : ℤ) :
    letI := universalReducedHaarCStarAlgebra α μ
    Function.Bijective (universalRegularHaarComparisonK α μ j) ↔
      Function.Bijective (nonUnitalKComparisonMap (universalRegularHaarComparison α μ).toNonUnitalAlgHom
        (continuous_universalRegularHaarComparison α μ) j) := by
  have h := regularHaarComparisonK_bijective_iff α μ (H := (faithfulCoefficientHilbert A).Carrier)
    (faithfulCoefficientRepresentation A).toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le (faithfulCoefficientRepresentation A))
    (map_star (faithfulCoefficientRepresentation A)) j (continuous_universalRegularHaarComparison α μ)
  delta universalRegularHaarComparisonK bundledHaarComparisonK universalRegularHaarComparison
    universalReducedHaarCStarAlgebra
  exact h

end Bost.LocallyCompact
