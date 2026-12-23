module

public import Bost.Analytic.ReducedCrossedProduct

@[expose] public section

noncomputable section
open scoped Classical

namespace Bost.Analytic

variable {𝕜 : Type} {G A H : Type*} [RCLike 𝕜] [Group G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [CompleteSpace A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def finiteRegularComparisonKEquiv [Fintype G] (hi : ∀ a, ‖ρ a‖ = ‖a‖) (j : ℤ) :=
  finiteGroupNonUnitalKEquiv (α := α) (R := reducedSubalgebra α ρ hρ) (regularComparison α ρ hρ)
    (uniformContinuous_regularComparison α ρ hρ) (norm_coefficient_le_regularComparison α ρ hρ hi)
    (denseRange_regularComparison α ρ hρ) j

end Bost.Analytic
