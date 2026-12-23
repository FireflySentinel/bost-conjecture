module

public import Bost.Analytic.DenseInvertibleFamilies
public import Bost.LocallyCompact.HaarCompactSpectralLift

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Bost.Analytic
open scoped Matrix.Norms.Operator unitInterval

namespace Bost.LocallyCompact

set_option backward.isDefEq.respectTransparency false

variable {𝕜 G A H ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a)) (hiso : ∀ a, ‖ρ a‖ = ‖a‖)
    [Fintype ι] [DecidableEq ι]

local notation "V" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "W" => BanachUnitization 𝕜 (reducedHaarSubalgebra α μ ρ hρ)
local notation "U" => Matrix ι ι V
local notation "D" => Matrix ι ι W

def compactRegularUnitizedMatrixContinuous : U →A[𝕜] D where
  toAlgHom := (compactRegularUnitizedComparison α μ ρ hρ).mapMatrix
  cont := continuous_matrix fun i j =>
    (continuous_compactRegularUnitizedComparison α μ ρ hρ).comp (continuous_apply_apply i j)

local notation "M" => compactRegularUnitizedMatrixContinuous (ι := ι) α μ ρ hρ

include hstar hiso in
theorem exists_compactHaarInvertibleFamilyLift {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (p : Z → D) (hp : Continuous p) (hunits : ∀ z, IsUnit (p z))
    {E : Set Z} (hE : IsClosed E) (a₀ : Z → U) (ha₀ : Continuous a₀)
    (ha₀E : ∀ z ∈ E, M (a₀ z) = p z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Z → U) (K : I × Z → D), Continuous a ∧ (∀ z, IsUnit (a z)) ∧
      (∀ z ∈ E, a z = a₀ z) ∧ (∀ z, ‖M (a z) - p z‖ < ε) ∧
      Continuous K ∧ (∀ z, IsUnit (K z)) ∧ (∀ z, K (0, z) = p z) ∧
      (∀ z, K (1, z) = M (a z)) ∧ (∀ z ∈ E, ∀ t, K (t, z) = p z) := by
  let : CompleteSpace D := inferInstanceAs (CompleteSpace (ι → ι → W))
  have hd : DenseRange M := DenseRange.piMap fun _ => DenseRange.piMap fun _ =>
    denseRange_compactRegularUnitizedComparison α μ ρ hρ
  have hu (a : U) : IsUnit (M a) → IsUnit a :=
    (isUnit_matrix_unitizedHaar_of_regular α μ ρ hρ hstar hiso a).mp
  let φ : U →ₗ[𝕜] D := AlgHom.toLinearMap (ContinuousAlgHom.toAlgHom M)
  have hφ : Continuous φ := ContinuousAlgHom.continuous M
  exact @exists_denseInvertibleFamilyLift 𝕜 U D Z _ Matrix.linftyOpNormedRing Matrix.linftyOpNormedSpace
    Matrix.linftyOpNormedRing Matrix.linftyOpNormedSpace _ _ _ _ φ hφ hd hu p hp hunits E hE a₀ ha₀ ha₀E ε hε

include hstar hiso in
theorem exists_compactHaarInvertibleHomotopyLift {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (p₀ p₁ : Z → U) (hp₀ : Continuous p₀) (hp₁ : Continuous p₁)
    (K : I × Z → D) (hK : Continuous K) (hKu : ∀ z, IsUnit (K z))
    (hK₀ : ∀ z, K (0, z) = M (p₀ z)) (hK₁ : ∀ z, K (1, z) = M (p₁ z))
    {S : Set Z} (hS : IsClosed S) (hpS : ∀ z ∈ S, p₀ z = p₁ z)
    (hKS : ∀ z ∈ S, ∀ t, K (t, z) = M (p₀ z)) :
    ∃ P : I × Z → U, Continuous P ∧ (∀ z, IsUnit (P z)) ∧
      (∀ z, P (0, z) = p₀ z) ∧ (∀ z, P (1, z) = p₁ z) ∧ (∀ z ∈ S, ∀ t, P (t, z) = p₀ z) := by
  let : CompleteSpace D := inferInstanceAs (CompleteSpace (ι → ι → W))
  have hd : DenseRange M := DenseRange.piMap fun _ => DenseRange.piMap fun _ =>
    denseRange_compactRegularUnitizedComparison α μ ρ hρ
  have hu (a : U) : IsUnit (M a) → IsUnit a :=
    (isUnit_matrix_unitizedHaar_of_regular α μ ρ hρ hstar hiso a).mp
  let φ : U →ₗ[𝕜] D := AlgHom.toLinearMap (ContinuousAlgHom.toAlgHom M)
  have hφ : Continuous φ := ContinuousAlgHom.continuous M
  exact @exists_denseInvertibleHomotopyLift 𝕜 U D Z _ Matrix.linftyOpNormedRing Matrix.linftyOpNormedSpace
    Matrix.linftyOpNormedRing Matrix.linftyOpNormedSpace _ _ _ _ φ hφ hd hu p₀ p₁ hp₀ hp₁
    K hK hKu hK₀ hK₁ S hS hpS hKS

end Bost.LocallyCompact
