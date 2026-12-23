module

public import Bost.Criterion.Haar.CompactGreenJulgDensity
public import Bost.LocallyCompact.HaarCompactPower

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement MeasureTheory MeasureTheory.Measure Filter

variable {𝕜 : Type} {A G : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

local instance greenCovarianceReal : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ 𝕜 A
local instance greenCovarianceTower : IsScalarTower ℝ 𝕜 A := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance greenCovarianceMulTower : IsScalarTower ℝ A A := ⟨fun r b d => smul_mul_assoc (r : 𝕜) b d⟩
local instance greenCovarianceSmulComm : SMulCommClass ℝ A A := ⟨fun r b d => smul_comm (r : 𝕜) b d⟩

theorem greenKernelIntegral_covariant [StarRing A] [CStarRing A] [StarModule 𝕜 A] [Fact (IsCStar 𝕜 A)]
    (f b : C(G,A)) (g : G) :
    greenRegularRightTranslate α g (greenKernelIntegral (𝕜 := 𝕜) μ (greenInvariantKernel α f) b) =
      greenKernelIntegral (𝕜 := 𝕜) μ (greenInvariantKernel α f) (greenRegularRightTranslate α g b) := by
  let : IsMulRightInvariant μ := compactHaarProbability_isMulRightInvariant μ
  apply ContinuousMap.ext
  intro s
  let K := greenInvariantKernel α f
  let L := (α.toContinuousLinearMap g).restrictScalars ℝ
  let h := fun t : G => K (s*g,t) * b t
  have hh : Continuous h := (K.continuous.comp (continuous_const.prodMk continuous_id)).mul b.continuous
  have hi : Integrable h μ := hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change L (∫ t, h t ∂μ) = ∫ t, K (s,t) * α g (b (t*g)) ∂μ
  rw [← L.integral_comp_comm hi]
  refine (integral_mul_right_eq_self (μ := μ) (fun t => L (h t)) g).symm.trans ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  change α g (greenInvariantKernel α f (s*g,t*g) * b (t*g)) = _
  rw [map_mul,greenInvariantKernel_covariant,← α.mul_apply,mul_inv_cancel,α.one_apply]

theorem greenKernelIntegral_crossed [StarRing A] [CStarRing A] [StarModule 𝕜 A] [Fact (IsCStar 𝕜 A)]
    (f b : C(G,A)) :
    greenCrossedVector α (greenKernelIntegral (𝕜 := 𝕜) μ (greenInvariantKernel α f) b) =
      compactHaarConvolution α μ f (greenCrossedVector α b) := by
  let : IsInvInvariant μ := compactHaarProbability_isInvInvariant μ
  let : IsMulRightInvariant μ := compactHaarProbability_isMulRightInvariant μ
  apply ContinuousMap.ext
  intro s
  let K := greenInvariantKernel α f
  let L := (α.toContinuousLinearMap s).restrictScalars ℝ
  let h := fun t : G => K (s,t) * b t
  have hh : Continuous h := (K.continuous.comp (continuous_const.prodMk continuous_id)).mul b.continuous
  have hi : Integrable h μ := hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change L (∫ t, h t ∂μ) = ∫ r, f r * α r (α (r⁻¹*s) (b (r⁻¹*s))) ∂μ
  rw [← L.integral_comp_comm hi]
  refine (integral_mul_right_eq_self (μ := μ) (fun t => L (h t)) s).symm.trans
    ((integral_inv_eq_self (fun r => L (h (r*s))) μ).symm.trans ?_)
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  change α s (greenInvariantKernel α f (s,r⁻¹*s) * b (r⁻¹*s)) =
    f r * α r (α (r⁻¹*s) (b (r⁻¹*s)))
  rw [greenInvariantKernel_apply,map_mul,← α.mul_apply,mul_inv_cancel,α.one_apply,
    ← α.mul_apply,mul_inv_cancel_left]
  congr 2
  group

open ContinuousLinearMap
open scoped InnerProductSpace

variable [StarRing A] [CStarRing A] [StarModule 𝕜 A] [Fact (IsCStar 𝕜 A)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)

def greenCoefficientField (b : C(G,A)) : C(G,H →L[𝕜] H) :=
  ⟨fun t => ρ (b t),(compactCoefficientCLM ρ hρ).continuous.comp b.continuous⟩

omit [T2Space G] [IsTopologicalGroup G] in
theorem greenCoefficientColumn_inner (hstar : ∀ a, ρ (star a) = star (ρ a)) (b d : C(G,A)) :
    (compactRegularColumn μ (greenCoefficientField ρ hρ b)).adjoint.comp
      (compactRegularColumn μ (greenCoefficientField ρ hρ d)) =
      ρ ((greenRegularModule (𝕜 := 𝕜) μ).inner (greenContinuousEmbed μ b) (greenContinuousEmbed μ d)) := by
  let : NormedSpace ℝ 𝕜 := @InnerProductSpace.toNormedSpace ℝ 𝕜 _ _ (@RCLike.toInnerProductSpaceReal 𝕜 _)
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left 𝕜
  intro w
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,MeasureTheory.L2.inner_def]
  rw [greenContinuousEmbed_inner]
  let F := (innerSL 𝕜 w).comp
    ((ContinuousLinearMap.apply 𝕜 H v).comp (compactCoefficientCLM ρ hρ))
  have hi : Integrable (fun t => star (b t) * d t) μ := (b.continuous.star.mul d.continuous)
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change _ = F (∫ t, star (b t) * d t ∂μ)
  rw [← F.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [compactRegularColumn_ae μ (greenCoefficientField ρ hρ b) w,
    compactRegularColumn_ae μ (greenCoefficientField ρ hρ d) v] with t hb hd
  rw [hb,hd]
  change ⟪ρ (b t) w,ρ (d t) v⟫_𝕜 = ⟪w,ρ (star (b t) * d t) v⟫_𝕜
  rw [map_mul,mul_apply_eq_comp,hstar,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

omit [T2Space G] [IsTopologicalGroup G] in
theorem greenCoefficientColumn_norm_le (hstar : ∀ a, ρ (star a) = star (ρ a)) (b : C(G,A)) :
    ‖compactRegularColumn μ (greenCoefficientField ρ hρ b)‖ ≤ ‖greenContinuousEmbed (𝕜 := 𝕜) μ b‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [pow_two,← ContinuousLinearMap.norm_adjoint_comp_self,greenCoefficientColumn_inner μ ρ hρ hstar,
    ← (greenRegularModule (𝕜 := 𝕜) μ).inner_norm]
  exact hρ _

end Bost.Criterion.Haar
