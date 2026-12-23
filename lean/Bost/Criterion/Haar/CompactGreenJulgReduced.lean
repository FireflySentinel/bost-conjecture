module

public import Bost.Criterion.Haar.CompactGreenJulgCovariance

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap

variable {𝕜 : Type} {A G : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [StarRing A] [CStarRing A]
  [StarModule 𝕜 A] [Fact (IsCStar 𝕜 A)]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.WeaklyRegular]
  [μ.InnerRegularCompactLTTop]

local instance greenReducedReal : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ 𝕜 A
local instance greenReducedTower : IsScalarTower ℝ 𝕜 A := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance greenReducedMulTower : IsScalarTower ℝ A A := ⟨fun r b d => smul_mul_assoc (r : 𝕜) b d⟩
local instance greenReducedSmulComm : SMulCommClass ℝ A A := ⟨fun r b d => smul_comm (r : 𝕜) b d⟩

local notation "M" => greenRegularModule (𝕜 := 𝕜) (B := A) μ
local notation "J" => greenContinuousEmbed (𝕜 := 𝕜) (B := A) μ

def greenCoefficientReversal (b : C(G,A)) : C(G,A) :=
  ⟨fun t => star (b t⁻¹),(b.continuous.comp continuous_inv).star⟩

omit [μ.WeaklyRegular] [μ.InnerRegularCompactLTTop] in
theorem greenKernelIntegral_pair (f b d : C(G,A)) :
    (M).inner (J b) (J (greenKernelIntegral (𝕜 := 𝕜) μ (greenInvariantKernel α f) d)) =
      compactHaarConvolution α μ (greenCoefficientReversal b)
        (compactHaarConvolution α μ f (greenCrossedVector α d)) 1 := by
  let : IsInvInvariant μ := compactHaarProbability_isInvInvariant μ
  let x := greenKernelIntegral (𝕜 := 𝕜) μ (greenInvariantKernel α f) d
  rw [greenContinuousEmbed_inner,← greenKernelIntegral_crossed α μ f d,compactHaarConvolution_apply]
  let F := fun t : G => greenCoefficientReversal b t * α t (greenCrossedVector α x (t⁻¹*1))
  change (∫ t, star (b t)*x t ∂μ) = ∫ t, F t ∂μ
  refine (integral_congr_ae (Eventually.of_forall ?_)).trans (integral_inv_eq_self F μ)
  intro t
  change star (b t) * x t = star (b (t⁻¹)⁻¹) * α t⁻¹ (α ((t⁻¹)⁻¹*1) (x ((t⁻¹)⁻¹*1)))
  rw [inv_inv,mul_one,← α.mul_apply,inv_mul_cancel,α.one_apply]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
  (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
  (hstar : ∀ a, ρ (star a) = star (ρ a))

local notation "Lr" => CovariantRepresentation.integratedHaarAlgHom (haarRegularCovariant α μ ρ hρ) μ
local notation "T" => greenKernelOperator (𝕜 := 𝕜) μ

include hstar in
theorem greenRegular_pair (f b d : C(G,A)) :
    ρ ((M).inner (J b) ((T) (greenInvariantKernel α f) (J d))) =
      (compactRegularColumn μ (greenCoefficientField ρ hρ b)).adjoint.comp
        ((Lr (compactHaarClass α μ f)).comp (compactRegularColumn μ (greenCoefficientField ρ hρ d))) := by
  let : IsInvInvariant μ := compactHaarProbability_isInvInvariant μ
  have hl : compactRegularLeftField ρ hρ (greenCoefficientReversal b) = greenCoefficientField ρ hρ b :=
    ContinuousMap.ext fun t => by
      change ρ (star (star (b (t⁻¹)⁻¹))) = ρ (b t)
      rw [inv_inv,star_star]
  have hr : compactRegularRightField α ρ hρ (greenCrossedVector α d) 1 = greenCoefficientField ρ hρ d :=
    ContinuousMap.ext fun t => by
      change ρ (α t⁻¹ (α (t*1) (d (t*1)))) = ρ (d t)
      rw [mul_one,← α.mul_apply,inv_mul_cancel,α.one_apply]
  rw [greenKernelOperator_embed,greenKernelIntegral_pair,compactHaarConvolution_sandwich α μ ρ hρ hstar,hl,hr]

variable (hiso : ∀ a, ‖ρ a‖ = ‖a‖)

include hiso hstar in
theorem greenRegular_norm_le (f : C(G,A)) : ‖(T) (greenInvariantKernel α f)‖ ≤ ‖Lr (compactHaarClass α μ f)‖ := by
  let R := Lr (compactHaarClass α μ f)
  let Q := (T) (greenInvariantKernel α f)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R)
  refine isClosed_property (greenContinuousEmbed_dense (𝕜 := 𝕜) (B := A) μ)
    (isClosed_le Q.continuous.norm (continuous_const.mul continuous_norm)) fun d => ?_
  let b := greenKernelIntegral (𝕜 := 𝕜) μ (greenInvariantKernel α f) d
  let U := compactRegularColumn μ (greenCoefficientField ρ hρ b)
  let V := compactRegularColumn μ (greenCoefficientField ρ hρ d)
  have hQ : Q (J d) = J b := greenKernelOperator_embed μ _ _
  have he : ρ ((M).inner (J b) (J b)) = U.adjoint.comp (R.comp V) := by
    have h := greenRegular_pair α μ ρ hρ hstar f b d
    change ρ ((M).inner (J b) (Q (J d))) = U.adjoint.comp (R.comp V) at h
    exact hQ ▸ h
  have hn : ‖J b‖^2 ≤ ‖J b‖ * (‖R‖ * ‖J d‖) := by
    calc
      _ = ‖ρ ((M).inner (J b) (J b))‖ := by rw [hiso,(M).inner_norm]
      _ = ‖U.adjoint.comp (R.comp V)‖ := congrArg norm he
      _ ≤ ‖U.adjoint‖ * ‖R.comp V‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖U‖ * (‖R‖ * ‖V‖) := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ _ := mul_le_mul (greenCoefficientColumn_norm_le μ ρ hρ hstar b)
        (mul_le_mul_of_nonneg_left (greenCoefficientColumn_norm_le μ ρ hρ hstar d) (norm_nonneg R))
        (by positivity) (norm_nonneg _)
  change ‖Q (J d)‖ ≤ ‖R‖ * ‖J d‖
  rw [hQ]
  rcases eq_or_lt_of_le (norm_nonneg (J b)) with hz|hp
  · rw [← hz]
    positivity
  · rw [pow_two] at hn
    exact (mul_le_mul_iff_right₀ hp).mp hn

end Bost.Criterion.Haar
