module

public import Definitions.LocallyCompact.HaarCrossedProduct

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
  [α.StronglyContinuous] [β.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]

variable [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

variable (φ : A →ₙₐ[𝕜] B) (hφ : Continuous φ)

def linearCoefficient : A →L[𝕜] B where
  toFun := φ
  map_add' := map_add φ
  map_smul' := map_smul φ
  cont := hφ

def mapCoefficientsL : HaarCrossedProduct α μ →L[𝕜] HaarCrossedProduct β μ :=
  (linearCoefficient φ hφ).compLpL 1 μ

variable (hEquiv : ∀ g a, φ (α g a) = β g (φ a))

def mapCoefficients : HaarCrossedProduct α μ →ₙₐ[𝕜] HaarCrossedProduct β μ where
  __ := (mapCoefficientsL φ hφ (α := α) (β := β) (μ := μ)).toLinearMap
  map_zero' := (mapCoefficientsL φ hφ (α := α) (β := β) (μ := μ)).map_zero
  map_mul' a b := by
    let L := mapCoefficientsL φ hφ (α := α) (β := β) (μ := μ)
    let convA := l1Convolution α μ
    let convB := l1Convolution β μ
    have coeL (x : HaarCrossedProduct α μ) :
        L x =ᵐ[μ] (fun g => φ (x g)) :=
      (linearCoefficient φ hφ).coeFn_compLp (show Lp A 1 μ from x)
    have hK : Integrable (convolutionKernel α a b) (μ.prod μ) :=
      (integrableConvolutionKernel α μ (L1.integrable_coeFn a) (L1.integrable_coeFn b)).property
    apply Lp.ext
    calc
      L (a * b) =ᵐ[μ]
          (fun g => φ (twistedConvolution α μ a b g)) :=
        (coeL (a*b)).trans ((convA.coe_mul a b a b Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl).fun_comp φ)
      _ =ᵐ[μ] twistedConvolution β μ (φ ∘ a) (φ ∘ b) :=
        by
          filter_upwards [hK.prod_left_ae] with g hg
          change linearCoefficient φ hφ (∫ h, convolutionKernel α a b (h,g) ∂μ) = _
          rw [← (linearCoefficient φ hφ).integral_comp_comm hg]
          apply integral_congr_ae
          apply ae_of_all
          intro h
          change φ (a h * α h (b (h⁻¹ * g))) = φ (a h) * β h (φ (b (h⁻¹ * g)))
          rw [map_mul, hEquiv]
      _ =ᵐ[μ] (L a * L b : HaarCrossedProduct β μ) := by
        change twistedConvolution β μ (fun g => φ (a g)) (fun g => φ (b g)) =ᵐ[μ]
          (convB.mul (L a) (L b) : G → B)
        exact (convB.coe_mul (L a) (L b) (fun g => φ (a g)) (fun g => φ (b g)) (coeL a) (coeL b)).symm

end Bost.LocallyCompact.HaarCrossedProduct
