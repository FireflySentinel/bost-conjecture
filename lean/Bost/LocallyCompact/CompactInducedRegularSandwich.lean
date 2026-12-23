module

public import Bost.LocallyCompact.CompactInducedHaarSupport
public import Bost.LocallyCompact.HaarRegularSandwich

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Bost.Analytic
open scoped Pointwise

namespace Bost.LocallyCompact

set_option backward.isDefEq.respectTransparency false

variable {𝕜 G A H : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [StarRing A] [CStarRing A] [StarModule ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [CompleteSpace A] {K : Subgroup G} (β : IsometricAction 𝕜 K A) [β.PreservesStar]
    [inducedRealSpace : NormedSpace ℝ (CompactInducedCoefficients β)]

local instance compactInducedSandwichRealModule : Module ℝ (CompactInducedCoefficients β) :=
  inducedRealSpace.toModule

variable [IsScalarTower ℝ 𝕜 (CompactInducedCoefficients β)]
    [IsScalarTower ℝ (CompactInducedCoefficients β) (CompactInducedCoefficients β)]
    [SMulCommClass ℝ (CompactInducedCoefficients β) (CompactInducedCoefficients β)]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [μ.InnerRegularCompactLTTop]

local notation "D" => CompactInducedCoefficients β
local notation "α" => compactInducedCoefficientAction β
local notation "π" => (QuotientGroup.mk : G → G ⧸ K)

omit [μ.InnerRegular] [μ.InnerRegularCompactLTTop] [LocallyCompactSpace G] [StarModule ℝ A]
  [IsScalarTower ℝ 𝕜 D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem inducedHaarSandwich_supported {u F v : C(G, D)} {L M M' R : Set (G ⧸ K)}
    (hu : HasCompactSupport u) (hF : HasCompactSupport F) (hv : HasCompactSupport v)
    (huS : InducedKernelSupported β u L M) (hvS : InducedKernelSupported β v M' R) :
    InducedKernelSupported β (twistedConvolution α μ u (twistedConvolution α μ F v)) L R := by
  obtain ⟨Cv, hCv⟩ := hv.exists_bound_of_continuous v.continuous
  have hFi : Integrable (F : G → D) μ := F.continuous.integrable_of_hasCompactSupport hF
  have hFv : Continuous (twistedConvolution α μ F v) :=
    continuous_twistedConvolution α μ hFi v.continuous hCv
  obtain ⟨C, hC⟩ := (hasCompactSupport_twistedConvolution α μ hF hv).exists_bound_of_continuous hFv
  have hFsup : InducedKernelSupported β F Set.univ Set.univ := fun _ _ h => False.elim
    (h.elim (fun h' => h' (mem_univ _)) (fun h' => h' (mem_univ _)))
  have hr := inducedKernelSupported_convolution β μ hFsup hvS
    (integrable_twistedConvolution_at α μ hFi v.continuous hCv)
  exact inducedKernelSupported_convolution β μ huS hr
    (integrable_twistedConvolution_at α μ (u.continuous.integrable_of_hasCompactSupport hu) hFv hC)

variable (ρ : CompactInducedCoefficients β →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)

local notation "P" => haarRegularCovariant α μ ρ hρ
local notation "Haar" => HaarCrossedProduct α μ

omit [StarModule ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem exists_inducedHaarSandwich_bound (hstar : ∀ a, ρ (star a) = star (ρ a))
    (hiso : ∀ a, ‖ρ a‖ = ‖a‖) (hK : IsCompact (K : Set G))
    (u v : C(G, D)) {L M M' R : Set (G ⧸ K)} (hL : IsCompact L) (hR : IsCompact R)
    (hu : HasCompactSupport u) (hv : HasCompactSupport v)
    (huS : InducedKernelSupported β u L M) (hvS : InducedKernelSupported β v M' R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : C(G, D)) (hF : HasCompactSupport F),
      ‖HaarCrossedProduct.ofIntegrable («α» := α) (μ := μ) u (u.continuous.integrable_of_hasCompactSupport hu) *
        (HaarCrossedProduct.ofIntegrable («α» := α) (μ := μ) F (F.continuous.integrable_of_hasCompactSupport hF) *
          HaarCrossedProduct.ofIntegrable («α» := α) (μ := μ) v (v.continuous.integrable_of_hasCompactSupport hv))‖ ≤
      C * ‖(P).integratedHaarAlgHom μ
        (HaarCrossedProduct.ofIntegrable («α» := α) F (F.continuous.integrable_of_hasCompactSupport hF))‖ := by
  let S := π ⁻¹' L * (π ⁻¹' R)⁻¹
  have hS : IsCompact S := (isCompact_preimage_compactCosetProjection K hK hL).mul
    (isCompact_preimage_compactCosetProjection K hK hR).inv
  obtain ⟨C, hC, hnorm⟩ := exists_haarRegularSandwich_norm_bound α μ ρ hρ hstar hiso u v hu hv hS
  refine ⟨μ.real S * C, by positivity, fun F hF => ?_⟩
  have hFi := F.continuous.integrable_of_hasCompactSupport (μ := μ) hF
  let f : Haar := HaarCrossedProduct.ofIntegrable («α» := α) F hFi
  let s := twistedConvolution α μ u (twistedConvolution α μ F v)
  have hsi : Integrable s μ := integrable_twistedConvolution α μ
    (u.continuous.integrable_of_hasCompactSupport hu)
      (integrable_twistedConvolution α μ hFi (v.continuous.integrable_of_hasCompactSupport hv))
  have hs := support_subset_endpoints_mul β (inducedHaarSandwich_supported β μ hu hF hv huS hvS)
  have hb (x : G) : ‖s x‖ ≤ S.indicator (fun _ => C * ‖(P).integratedHaarAlgHom μ f‖) x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact hnorm F hF x hx
    · have hs₀ : s x = 0 := Function.notMem_support.mp (fun h => hx (hs h))
      rw [indicator_of_notMem hx, hs₀, norm_zero]
  have hi : Integrable (S.indicator (fun _ => C * ‖(P).integratedHaarAlgHom μ f‖)) μ :=
    (integrableOn_const (hS.measure_lt_top (μ := μ)).ne).integrable_indicator hS.isClosed.measurableSet
  rw [← haarClass_twistedConvolution α μ, ← haarClass_twistedConvolution α μ, HaarCrossedProduct.norm_eq]
  have he : (HaarCrossedProduct.ofIntegrable («α» := α) s hsi : G → D) =ᵐ[μ] s :=
    HaarCrossedProduct.coe_ofIntegrable s hsi
  refine (integral_congr_ae (he.fun_comp norm)).trans_le ?_
  calc
    _ ≤ ∫ x, S.indicator (fun _ => C * ‖(P).integratedHaarAlgHom μ f‖) x ∂μ := integral_mono hsi.norm hi hb
    _ = (μ.real S * C) * ‖(P).integratedHaarAlgHom μ f‖ := by
      rw [integral_indicator_const _ hS.isClosed.measurableSet, smul_eq_mul, mul_assoc]

end Bost.LocallyCompact
