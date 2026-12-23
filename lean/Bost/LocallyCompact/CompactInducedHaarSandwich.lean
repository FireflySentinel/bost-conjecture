module

public import Bost.LocallyCompact.CompactInducedHaarDensity
public import Bost.LocallyCompact.CompactInducedRegularSandwich

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact


variable {𝕜 : Type} [RCLike 𝕜] {G A H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [NormalSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [StarRing A] [CStarRing A] [StarModule ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [CompleteSpace A] {K : Subgroup G} (β : IsometricAction 𝕜 K A) [β.PreservesStar]
    [T2Space (G ⧸ K)] [LocallyCompactSpace (G ⧸ K)]
    [inducedRealSpace : NormedSpace ℝ (CompactInducedCoefficients β)]

local instance compactInducedEndpointRealModule : Module ℝ (CompactInducedCoefficients β) :=
  inducedRealSpace.toModule

variable [IsScalarTower ℝ 𝕜 (CompactInducedCoefficients β)]
    [IsScalarTower ℝ (CompactInducedCoefficients β) (CompactInducedCoefficients β)]
    [SMulCommClass ℝ (CompactInducedCoefficients β) (CompactInducedCoefficients β)]
    [IsScalarTower 𝕜 (CompactInducedCoefficients β) (CompactInducedCoefficients β)]
    [SMulCommClass 𝕜 (CompactInducedCoefficients β) (CompactInducedCoefficients β)]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [μ.InnerRegularCompactLTTop]
    (ρ : CompactInducedCoefficients β →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a)) (hiso : ∀ a, ‖ρ a‖ = ‖a‖)

local notation "D" => CompactInducedCoefficients β
local notation "α" => compactInducedCoefficientAction β
local notation "B" => HaarCrossedProduct α μ
local notation "Rᵣ" => reducedHaarSubalgebra α μ ρ hρ
local notation "f" => regularHaarComparison α μ ρ hρ

def compactEndpointHaarKernels : Set B :=
  {u | ∃ (k : G → D) (hk : Integrable k μ) (L R : Set (G ⧸ K)),
    Continuous k ∧ IsCompact L ∧ IsCompact R ∧ InducedKernelSupported β k L R ∧
      u = HaarCrossedProduct.ofIntegrable («α» := α) k hk}

omit [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] [StarModule ℝ A]
  [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
include hstar hiso in
theorem exists_norm_inducedHaar_sandwich_le (hK : IsCompact (K : Set G))
    {d e : B} (hd : d ∈ compactEndpointHaarKernels β μ) (he : e ∈ compactEndpointHaarKernels β μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖d * (a * e)‖ ≤ C * ‖f a‖ := by
  have hf : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun a =>
    (norm_regularHaarComparison_le α μ ρ hρ a).trans_eq (one_mul _).symm
  let S := compactEndpointHaarKernels β μ
  have hS : Dense S := dense_inducedHaarSupportedKernels β μ hK
  obtain ⟨u, hui, L, M, hu, hL, hM, huS, rfl⟩ := hd
  obtain ⟨v, hvi, M', R, hv, hM', hR, hvS, rfl⟩ := he
  let U : C(G, D) := ⟨u, hu⟩
  let V : C(G, D) := ⟨v, hv⟩
  let b : B := HaarCrossedProduct.ofIntegrable («α» := α) u hui
  let b' : B := HaarCrossedProduct.ofIntegrable («α» := α) v hvi
  have hU : HasCompactSupport U := hasCompactSupport_inducedKernelSupported β hK huS hL hM
  have hV : HasCompactSupport V := hasCompactSupport_inducedKernelSupported β hK hvS hM' hR
  obtain ⟨C, hC, hCbound⟩ := exists_inducedHaarSandwich_bound β μ ρ hρ hstar hiso hK U V hL hR hU hV huS hvS
  let T : Set B := {a | ‖b * (a * b')‖ ≤ C * ‖f a‖}
  have hT : IsClosed T :=
    isClosed_le (continuous_const.mul (continuous_id.mul continuous_const)).norm
      (continuous_const.mul hf.norm)
  have hsub : S ⊆ T := by
    rintro _ ⟨k, hki, L', R', hk, hL', hR', hkS, rfl⟩
    let F : C(G, D) := ⟨k, hk⟩
    have hF : HasCompactSupport F := hasCompactSupport_inducedKernelSupported β hK hkS hL' hR'
    exact hCbound F hF
  exact ⟨C, hC, fun a => closure_minimal hsub hT (hS a)⟩

end Bost.LocallyCompact
