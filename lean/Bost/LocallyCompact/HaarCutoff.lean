module

public import Bost.LocallyCompact.C0Action
public import Bost.LocallyCompact.HaarCrossedProduct
public import Bost.LocallyCompact.HaarModular

@[expose] public section

noncomputable section
open scoped Pointwise ZeroAtInfty NNReal
open Filter Set MeasureTheory MeasureTheory.Measure Topology ZeroAtInftyContinuousMap
open Bost.Analytic

namespace Bost.LocallyCompact

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ProperSMul G X]

structure HaarCutoff (μ : Measure G) where
  function : C(X, ℝ)
  compactSupport : HasCompactSupport function
  nonneg : ∀ x, 0 ≤ function x
  integrable_orbit : ∀ x, Integrable (fun g : G => function (g⁻¹ • x)) μ
  normalize : ∀ x, ∫ g : G, function (g⁻¹ • x) ∂μ = 1

variable {μ : Measure G} [IsHaarMeasure μ] [SFinite μ]

def halfModular (g : G) : ℝ := Real.sqrt (modularCharacter g)

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem halfModular_mul (g h : G) : halfModular (g * h) = halfModular g * halfModular h := by
  simp only [halfModular, map_mul, NNReal.coe_mul]
  exact Real.sqrt_mul (NNReal.coe_nonneg _) _

theorem continuous_halfModular : Continuous (halfModular (G := G)) :=
  Real.continuous_sqrt.comp (NNReal.continuous_coe.comp (continuous_modularCharacter (haar (G := G))))

namespace HaarCutoff
variable (c : HaarCutoff (X := X) μ) (𝕜 : Type*) [RCLike 𝕜]

def coefficient (g : G) : C₀(X, 𝕜) := by
  let f := fun x => algebraMap ℝ 𝕜 (halfModular g * cutoffCoefficient c.function g x)
  have hf : Continuous f := (algebraMap_isometry ℝ 𝕜).continuous.comp
    (continuous_const.mul (Real.continuous_sqrt.comp
      (c.function.continuous.mul (c.function.continuous.comp (continuous_const_smul g⁻¹)))))
  have hs : Function.support f ⊆ tsupport c.function := by
    intro x hx
    by_contra h
    have h0 := image_eq_zero_of_notMem_tsupport h
    exact hx (by simp [f, cutoffCoefficient, h0])
  have hc : HasCompactSupport f :=
    c.compactSupport.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_closure)
  exact ⟨⟨f,hf⟩, hc.is_zero_at_infty⟩

omit [SecondCountableTopology G] [T2Space G] [BorelSpace G] [T2Space X] [μ.IsHaarMeasure]
    [SFinite μ] in
@[simp] theorem coefficient_apply (g : G) (x : X) :
    c.coefficient 𝕜 g x = algebraMap ℝ 𝕜 (halfModular g * cutoffCoefficient c.function g x) := rfl

omit [T2Space X] [μ.IsHaarMeasure] [SFinite μ] in
theorem continuous_coefficient : Continuous (c.coefficient 𝕜) := by
  refine continuous_of_compact_support_family (c.coefficient 𝕜) ?_ c.compactSupport ?_
  · simp only [coefficient_apply, cutoffCoefficient]
    exact (algebraMap_isometry ℝ 𝕜).continuous.comp
      ((continuous_halfModular.comp continuous_fst).mul
        (Real.continuous_sqrt.comp ((c.function.continuous.comp continuous_snd).mul
          (c.function.continuous.comp (continuous_fst.inv.smul continuous_snd)))))
  · intro g x hx
    simp [cutoffCoefficient, image_eq_zero_of_notMem_tsupport hx]

omit [SecondCountableTopology G] [BorelSpace G] [T2Space X] [μ.IsHaarMeasure] [SFinite μ] in
theorem hasCompactSupport_coefficient : HasCompactSupport (c.coefficient 𝕜) := by
  let K := tsupport c.function
  have hK : IsCompact K := c.compactSupport
  let D := {g : G | (g • K ∩ K).Nonempty}
  have hD : IsCompact D := ProperSMul.isCompact_setOfPred_inter_nonempty hK hK
  refine hD.of_isClosed_subset isClosed_closure (closure_minimal ?_ hD.isClosed)
  intro g hg
  by_contra h
  apply hg
  ext x
  by_cases hx : c.function x = 0
  · simp [cutoffCoefficient, hx]
  · have hx' : c.function (g⁻¹ • x) = 0 := by
      by_contra hy
      exact h ⟨x, ⟨g⁻¹ • x, subset_closure hy, smul_inv_smul g x⟩, subset_closure hx⟩
    simp [cutoffCoefficient, hx']

omit [T2Space X] [SFinite μ] in
theorem integrable_coefficient : Integrable (c.coefficient 𝕜) μ :=
  c.continuous_coefficient 𝕜 |>.integrable_of_hasCompactSupport (c.hasCompactSupport_coefficient 𝕜)

def projection : HaarCrossedProduct (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := X) (A := 𝕜)) μ :=
  HaarCrossedProduct.ofIntegrable (c.coefficient 𝕜) (c.integrable_coefficient 𝕜)

private def evaluate (x : X) : C₀(X, 𝕜) →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by
      change ‖f x‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact f.toBCF.norm_coe_le_norm x)

omit [T2Space X] [SFinite μ] in
theorem convolution_coefficient (g : G) :
    twistedConvolution (zeroAtInftyAction (𝕜 := 𝕜)) μ (c.coefficient 𝕜) (c.coefficient 𝕜) g =
      c.coefficient 𝕜 g := by
  let α := zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := X) (A := 𝕜)
  let f (h : G) := convolutionKernel α (c.coefficient 𝕜) (c.coefficient 𝕜) (h,g)
  have hF : Integrable f μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · change Continuous fun h => c.coefficient 𝕜 h * α h (c.coefficient 𝕜 (h⁻¹ * g))
      exact (c.continuous_coefficient 𝕜).mul
        (α.continuous_uncurry.comp (continuous_id.prodMk
          ((c.continuous_coefficient 𝕜).comp (continuous_inv.mul continuous_const))))
    · have hs : Function.support f ⊆ tsupport (c.coefficient 𝕜) := by
        intro h hh
        by_contra hc
        apply hh
        change c.coefficient 𝕜 h * α h (c.coefficient 𝕜 (h⁻¹ * g)) = 0
        rw [image_eq_zero_of_notMem_tsupport hc, zero_mul]
      exact (c.hasCompactSupport_coefficient 𝕜).of_isClosed_subset isClosed_closure
        (closure_minimal hs isClosed_closure)
  ext x
  change evaluate (𝕜 := 𝕜) x (∫ h, f h ∂μ) = c.coefficient 𝕜 g x
  rw [← (evaluate (𝕜 := 𝕜) x).integral_comp_comm hF]
  calc
    (∫ h, evaluate (𝕜 := 𝕜) x (f h) ∂μ) =
        ∫ h, c.coefficient 𝕜 g x * algebraMap ℝ 𝕜 (c.function (h⁻¹ • x)) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro h
      change c.coefficient 𝕜 h x * c.coefficient 𝕜 (h⁻¹ * g) (h⁻¹ • x) = _
      simp only [coefficient_apply, ← map_mul]
      congr 1
      calc
        (halfModular h * cutoffCoefficient c.function h x) *
            (halfModular (h⁻¹ * g) * cutoffCoefficient c.function (h⁻¹ * g) (h⁻¹ • x)) =
          (halfModular h * halfModular (h⁻¹ * g)) *
            (cutoffCoefficient c.function h x * cutoffCoefficient c.function (h⁻¹ * g) (h⁻¹ • x)) := by ring
        _ = _ := by
          rw [← halfModular_mul, mul_inv_cancel_left, cutoffCoefficient_mul _ c.nonneg]
          ring
    _ = c.coefficient 𝕜 g x := by
      let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealLI.toContinuousLinearMap
      change (∫ h, c.coefficient 𝕜 g x * L (c.function (h⁻¹ • x)) ∂μ) = _
      have hi := L.integrable_comp (c.integrable_orbit x)
      rw [integral_const_mul_of_integrable hi, L.integral_comp_comm (c.integrable_orbit x), c.normalize]
      change c.coefficient 𝕜 g x * (algebraMap ℝ 𝕜) 1 = _
      simp

omit [T2Space X] in
theorem projection_idempotent : c.projection 𝕜 * c.projection 𝕜 = c.projection 𝕜 := by
  apply HaarCrossedProduct.ext
  let α := zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := X) (A := 𝕜)
  have he : (c.projection 𝕜 : G → C₀(X, 𝕜)) =ᵐ[μ] c.coefficient 𝕜 :=
    HaarCrossedProduct.coe_ofIntegrable (α := α) (c.coefficient 𝕜) (c.integrable_coefficient 𝕜)
  have hidem : twistedConvolution α μ (c.coefficient 𝕜) (c.coefficient 𝕜) =ᵐ[μ]
      c.coefficient 𝕜 := ae_of_all _ (c.convolution_coefficient 𝕜)
  exact (HaarCrossedProduct.coe_mul _ _).trans
    ((twistedConvolution_congr _ _ he he).trans (hidem.trans he.symm))

end HaarCutoff
end Bost.LocallyCompact
