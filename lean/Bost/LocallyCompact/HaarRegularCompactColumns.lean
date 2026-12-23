module

public import Bost.LocallyCompact.HaarCompactConvolution
public import Bost.LocallyCompact.RegularRepresentation

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.LocallyCompact

variable {𝕜 G A H : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (μ : Measure G) [IsProbabilityMeasure μ]

def compactColumnContinuous (T : C(G, H →L[𝕜] H)) : H →L[𝕜] C(G, H) := by
  let F : H →ₗ[𝕜] C(G, H) :=
    { toFun := fun v => ⟨fun g => T g v, T.continuous.clm_apply continuous_const⟩
      map_add' v w := ContinuousMap.ext fun g => map_add (T g) v w
      map_smul' r v := ContinuousMap.ext fun g => map_smul (T g) r v }
  refine F.mkContinuous ‖T‖ fun v => (ContinuousMap.norm_le (F v) (mul_nonneg (norm_nonneg T) (norm_nonneg v))).mpr fun g => ?_
  change ‖T g v‖ ≤ ‖T‖ * ‖v‖
  exact ((T g).le_opNorm v).trans (mul_le_mul_of_nonneg_right (T.norm_coe_le_norm g) (norm_nonneg v))

def compactRegularColumn (T : C(G, H →L[𝕜] H)) : H →L[𝕜] HaarL2 (H := H) μ :=
  (ContinuousMap.toLp 2 μ 𝕜).comp (compactColumnContinuous T)

omit [Group G] [IsTopologicalGroup G] [CompleteSpace H] in
theorem compactRegularColumn_ae (T : C(G, H →L[𝕜] H)) (v : H) :
    (compactRegularColumn μ T v : G → H) =ᵐ[μ] fun g => T g v :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := 𝕜) (compactColumnContinuous T v)

omit [Group G] [IsTopologicalGroup G] [CompleteSpace H] in
theorem norm_compactRegularColumn_le (T : C(G, H →L[𝕜] H)) : ‖compactRegularColumn μ T‖ ≤ ‖T‖ := by
  have hToLp : ‖(ContinuousMap.toLp 2 μ 𝕜 : C(G, H) →L[𝕜] HaarL2 (H := H) μ)‖ ≤ 1 := by
    simpa only [measureUnivNNReal, measure_univ, ENNReal.toNNReal_one, NNReal.coe_one, Real.one_rpow]
      using (ContinuousMap.toLp_norm_le (E := H) (𝕜 := 𝕜) (p := 2) μ)
  have hcont : ‖compactColumnContinuous T‖ ≤ ‖T‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro v
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    intro g
    change ‖T g v‖ ≤ ‖T‖ * ‖v‖
    exact ((T g).le_opNorm v).trans (mul_le_mul_of_nonneg_right (T.norm_coe_le_norm g) (norm_nonneg v))
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hToLp hcont (norm_nonneg _) zero_le_one)).trans_eq (one_mul _)

variable [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)

def compactCoefficientCLM : A →L[𝕜] (H →L[𝕜] H) :=
  ({ toFun := ρ
     map_add' := map_add ρ
     map_smul' := map_smul ρ } : A →ₗ[𝕜] (H →L[𝕜] H)).mkContinuous 1
    (fun a => (hρ a).trans_eq (one_mul _).symm)

def compactRegularRightField (v : C(G, A)) (x : G) : C(G, H →L[𝕜] H) :=
  ⟨fun s => ρ (α s⁻¹ (v (s * x))), (compactCoefficientCLM ρ hρ).continuous.comp
    (α.continuous_uncurry.comp (continuous_inv.prodMk (v.continuous.comp (continuous_id.mul continuous_const))))⟩

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace H] in
theorem norm_compactRegularRightField_le (v : C(G, A)) (x : G) : ‖compactRegularRightField α ρ hρ v x‖ ≤ ‖v‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun _ =>
    (hρ _).trans ((α.norm_apply _ _).le.trans (v.norm_coe_le_norm _))

variable [StarRing A] [CStarRing A]

def compactRegularLeftField (u : C(G, A)) : C(G, H →L[𝕜] H) :=
  ⟨fun s => ρ (star (u s⁻¹)), (compactCoefficientCLM ρ hρ).continuous.comp (u.continuous.comp continuous_inv).star⟩

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace H] in
theorem norm_compactRegularLeftField_le (u : C(G, A)) : ‖compactRegularLeftField ρ hρ u‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun _ =>
    (hρ _).trans ((norm_star _).le.trans (u.norm_coe_le_norm _))

end Bost.LocallyCompact
