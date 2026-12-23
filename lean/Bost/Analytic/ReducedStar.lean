module

public import Bost.Analytic.ReducedCrossedProduct
public import Bost.Analytic.CrossedInvolution
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap Bost.CrossedProduct

namespace Bost.Analytic

variable {𝕜 G A H : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) [α.PreservesStar]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a))

omit [α.PreservesStar] in
theorem regularCovariant_star_group (g : G) :
    star ((regularCovariant α ρ hρ).group g) = (regularCovariant α ρ hρ).group g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [lp.inner_eq_tsum, regularCovariant_group_apply, inv_inv]
  have he := (Equiv.mulLeft g⁻¹).tsum_eq (fun k : G => ⟪x (g * k), y k⟫_𝕜)
  change (∑' k : G, ⟪x (g * (g⁻¹ * k)), y (g⁻¹ * k)⟫_𝕜) = _ at he
  simpa only [mul_inv_cancel_left] using he.symm

include hstar

theorem regularCovariant_star_representation (a : A) :
    star ((regularCovariant α ρ hρ).representation a) =
      (regularCovariant α ρ hρ).representation (star a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [lp.inner_eq_tsum, regularCovariant_representation_apply]
  apply tsum_congr
  intro k
  rw [IsometricAction.PreservesStar.map_star, hstar, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

variable [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

theorem regularIntegrated_star_single (g : G) (a : A) :
    (regularCovariant α ρ hρ).integrated (star (single g a)) =
      star ((regularCovariant α ρ hρ).integrated (single g a)) := by
  change (regularCovariant α ρ hρ).integrated (involution α (single g a)) = _
  rw [involution_single, CovariantRepresentation.integrated_single, CovariantRepresentation.integrated_single]
  simp only [CovariantRepresentation.homogeneous, star_mul, regularCovariant_star_group,
    regularCovariant_star_representation α ρ hρ hstar]
  exact ((regularCovariant α ρ hρ).covariant g⁻¹ (star a)).symm

theorem regularIntegrated_star (a : CrossedProduct α) :
    (regularCovariant α ρ hρ).integrated (star a) =
      star ((regularCovariant α ρ hρ).integrated a) := by
  let P := regularCovariant α ρ hρ
  have hL := (a.hasSum_single.map (starAddEquiv : CrossedProduct α ≃+ CrossedProduct α)
      continuous_star).map P.integrated P.continuous_integrated
  have hR := (a.hasSum_single.map P.integrated P.continuous_integrated).map
    (starAddEquiv : (L2Vectors G H →L[𝕜] L2Vectors G H) ≃+ (L2Vectors G H →L[𝕜] L2Vectors G H))
      continuous_star
  change HasSum (fun g => P.integrated (star (single g (a g)))) (P.integrated (star a)) at hL
  change HasSum (fun g => star (P.integrated (single g (a g)))) (star (P.integrated a)) at hR
  have he : (fun g => P.integrated (star (single g (a g)))) =
      fun g => star (P.integrated (single g (a g))) :=
    funext fun g => regularIntegrated_star_single α ρ hρ hstar g (a g)
  rw [he] at hL
  exact hL.unique hR

def reducedStarSubalgebra : NonUnitalStarSubalgebra 𝕜 (L2Vectors G H →L[𝕜] L2Vectors G H) where
  toNonUnitalSubalgebra := reducedSubalgebra α ρ hρ
  star_mem' := by
    intro z hz
    let P := regularCovariant α ρ hρ
    have hs : closure (Set.range P.integrated) ⊆ star ⁻¹' closure (Set.range P.integrated) :=
      closure_minimal (fun z ⟨a, ha⟩ => subset_closure
        ⟨star a, (regularIntegrated_star α ρ hρ hstar a).trans (congrArg star ha)⟩)
        (isClosed_closure.preimage continuous_star)
    exact hs hz

instance : CompleteSpace (reducedStarSubalgebra α ρ hρ hstar) :=
  (NonUnitalSubalgebra.isClosed_topologicalClosure _).completeSpace_coe

def regularStarComparison : CrossedProduct α →⋆ₙₐ[𝕜] reducedStarSubalgebra α ρ hρ hstar where
  toNonUnitalAlgHom := regularComparison α ρ hρ
  map_star' a := Subtype.ext (regularIntegrated_star α ρ hρ hstar a)

end Bost.Analytic
