module

public import Definitions.LocallyCompact.HaarFunctoriality

public import Bost.LocallyCompact.HaarCrossedProduct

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

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] in
theorem coe_mapCoefficientsL (a : HaarCrossedProduct α μ) :
    (mapCoefficientsL φ hφ a : HaarCrossedProduct β μ) =ᵐ[μ] (fun g => φ (a g)) :=
  (linearCoefficient φ hφ).coeFn_compLp (show Lp A 1 μ from a)

variable (hEquiv : ∀ g a, φ (α g a) = β g (φ a))

include hφ hEquiv in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [β.StronglyContinuous] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem map_twistedConvolution (f k : G → A) (hf : Integrable f μ) (hk : Integrable k μ) :
    (fun g => φ (twistedConvolution α μ f k g)) =ᵐ[μ]
      twistedConvolution β μ (φ ∘ f) (φ ∘ k) := by
  filter_upwards [(integrable_convolutionKernel α μ hf hk).prod_left_ae] with g hg
  change linearCoefficient φ hφ (∫ h, convolutionKernel α f k (h,g) ∂μ) = _
  rw [← (linearCoefficient φ hφ).integral_comp_comm hg]
  apply integral_congr_ae
  apply ae_of_all
  intro h
  change φ (f h * α h (k (h⁻¹ * g))) = φ (f h) * β h (φ (k (h⁻¹ * g)))
  rw [map_mul, hEquiv]

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] in
theorem continuous_mapCoefficients :
    Continuous (mapCoefficients φ hφ hEquiv : HaarCrossedProduct α μ → HaarCrossedProduct β μ) :=
  (mapCoefficientsL φ hφ).continuous

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] in
theorem coe_mapCoefficients (a : HaarCrossedProduct α μ) :
    (mapCoefficients φ hφ hEquiv a : HaarCrossedProduct β μ) =ᵐ[μ] (fun g => φ (a g)) :=
  coe_mapCoefficientsL φ hφ a

end Bost.LocallyCompact.HaarCrossedProduct
