module

public import Bost.LocallyCompact.IntegratedAdjoint
public import Bost.LocallyCompact.RegularRepresentation

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set

namespace Bost.LocallyCompact

variable {𝕜 G A H : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [StarRing A] [CStarRing A] [StarModule ℝ A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] [α.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a))

local notation "V" => HaarL2 (H := H) μ

include hstar in
omit [StarModule ℝ A] in
theorem haarRegularIntegrated_star (a : HaarCrossedProduct α μ) :
    (haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ (star a) =
      star ((haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ a) :=
  (haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom_star μ
    (haarRegularCovariant_star_group α μ ρ hρ)
    (haarRegularCovariant_star_representation α μ ρ hρ hstar) a

def reducedHaarStarSubalgebra : NonUnitalStarSubalgebra 𝕜 (V →L[𝕜] V) where
  toNonUnitalSubalgebra := reducedHaarSubalgebra α μ ρ hρ
  star_mem' := by
    intro z hz
    let f := (haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ
    have hs : closure (range f) ⊆ star ⁻¹' closure (range f) :=
      closure_minimal (fun z ⟨a, ha⟩ => subset_closure
        ⟨star a, (haarRegularIntegrated_star α μ ρ hρ hstar a).trans (congrArg star ha)⟩)
        (isClosed_closure.preimage continuous_star)
    exact hs hz

instance : CompleteSpace (reducedHaarStarSubalgebra α μ ρ hρ hstar) :=
  (NonUnitalSubalgebra.isClosed_topologicalClosure _).completeSpace_coe

def regularHaarStarComparison : HaarCrossedProduct α μ →⋆ₙₐ[𝕜] reducedHaarStarSubalgebra α μ ρ hρ hstar where
  toNonUnitalAlgHom := regularHaarComparison α μ ρ hρ
  map_star' a := Subtype.ext (haarRegularIntegrated_star α μ ρ hρ hstar a)

omit [StarModule ℝ A] in
theorem norm_regularHaarStarComparison_le (a : HaarCrossedProduct α μ) :
    ‖regularHaarStarComparison α μ ρ hρ hstar a‖ ≤ ‖a‖ :=
  norm_regularHaarComparison_le α μ ρ hρ a

omit [StarModule ℝ A] in
theorem denseRange_regularHaarStarComparison : DenseRange (regularHaarStarComparison α μ ρ hρ hstar) :=
  denseRange_regularHaarComparison α μ ρ hρ

end Bost.LocallyCompact
