module

public import Bost.LocallyCompact.HaarRegularPairCoordinate

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.LocallyCompact


variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G)
    [IsMulLeftInvariant μ] [SFinite μ] (M : ContinuousLength G)

local notation "W" => WeightedHaarCrossedProduct α μ M
local notation "E" => haarDescendedBanachPair α μ M (regularPair 𝕜 A)

def haarRegularUnitCompactAction
    (hApprox : ∀ (b : W) {ε : ℝ}, 0 < ε → ∃ e : W, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε) :
    W →ₙₐ[𝕜] (E).compactOperatorAlgebra :=
  (haarRegularPairCoordinates α μ M).symm.transportCompact.comp (regularCompactComparison 𝕜 W hApprox)

theorem haarRegularUnitCompactAction_isometry
    (hApprox : ∀ (b : W) {ε : ℝ}, 0 < ε → ∃ e : W, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε) :
    Isometry (haarRegularUnitCompactAction α μ M hApprox) :=
  (haarRegularPairCoordinates α μ M).symm.transportCompact_isometry.comp
    (regularCompactComparison_isometry 𝕜 W hApprox)

theorem haarRegularUnitCompactAction_surjective
    (hApprox : ∀ (b : W) {ε : ℝ}, 0 < ε → ∃ e : W, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε) :
    Function.Surjective (haarRegularUnitCompactAction α μ M hApprox) :=
  (haarRegularPairCoordinates α μ M).symm.transportCompact_surjective.comp
    (regularCompactComparison_surjective 𝕜 W hApprox)

theorem transport_operatorComponents_haarRegularUnitCompactAction
    (hApprox : ∀ (b : W) {ε : ℝ}, 0 < ε → ∃ e : W, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε) (a : W) :
    (haarRegularPairCoordinates α μ M).transportOperator
      ((E).operatorComponents (haarRegularUnitCompactAction α μ M hApprox a).val) =
        regularOperator 𝕜 W a :=
  (haarRegularPairCoordinates α μ M).transport_operatorComponents_transportCompact_symm
    (regularCompactComparison 𝕜 W hApprox a)

end Bost.LocallyCompact
