module

public import Bost.Criterion.Gamma.CutoffIsometry

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Topology ContinuousLinearMap
open Bost.Analytic Bost.LocallyCompact Bost.TopSide
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty Pointwise

namespace Bost.Criterion.Gamma

universe v w z

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

theorem integral_comp_inv_mulRight_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : G → E) (x : G) :
    ∫ g, modularWeight g • q (g⁻¹ * x) ∂μ = modularWeight x • ∫ z, modularWeight z • q z ∂μ := by
  have hinv (h : G → E) : ∫ g, h g⁻¹ ∂μ = ∫ g, (modularCharacter g : ℝ≥0) • h g ∂μ := by
    calc ∫ g, h g⁻¹ ∂μ = ∫ g, h g ∂(μ.map fun g : G => g⁻¹) :=
          ((MeasurableEquiv.inv G).measurableEmbedding.integral_map h).symm
      _ = ∫ g, h g ∂(μ.withDensity modularDensity) := by rw [map_inv_eq_withDensity_modular μ]
      _ = _ := integral_withDensity_eq_integral_smul
          (continuous_modularCharacter μ).measurable h
  have hr (h : G → E) : ∫ g, h (g * x) ∂μ = (modularCharacter x : ℝ≥0) • ∫ g, h g ∂μ := by
    calc ∫ g, h (g * x) ∂μ = ∫ g, h g ∂(μ.map fun g : G => g * x) :=
          ((MeasurableEquiv.mulRight x).measurableEmbedding.integral_map h).symm
      _ = ∫ g, h g ∂((modularCharacterFun x) • μ) := by
          rw [map_right_mul_eq_modularCharacterFun_smul]
      _ = _ := integral_smul_nnreal_measure h _
  have h₁ : ∫ g, modularWeight g • q (g⁻¹ * x) ∂μ = ∫ g, modularWeight g • q (g * x) ∂μ := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun g => ?_))
      ((hinv fun g => modularWeight g⁻¹ • q (g * x)).trans
        (integral_congr_ae (Eventually.of_forall fun g => ?_)))
    · change modularWeight g • q (g⁻¹ * x) = modularWeight g⁻¹⁻¹ • q (g⁻¹ * x)
      rw [inv_inv]
    · change (modularCharacter g : ℝ) • (modularWeight g⁻¹ • q (g * x)) =
        modularWeight g • q (g * x)
      rw [smul_smul, ← modularWeight_sq, mul_assoc, modularWeight_mul_inv, mul_one]
  have h₂ : ∫ g, modularWeight g • q (g * x) ∂μ =
      ∫ g, modularWeight (g * x * x⁻¹) • q (g * x) ∂μ := by
    simp only [mul_inv_cancel_right]
  rw [h₁, h₂, hr fun z => modularWeight (z * x⁻¹) • q z]
  have h₃ : ∫ z, modularWeight (z * x⁻¹) • q z ∂μ =
      modularWeight x⁻¹ • ∫ z, modularWeight z • q z ∂μ := by
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change modularWeight (z * x⁻¹) • q z = modularWeight x⁻¹ • modularWeight z • q z
    rw [smul_smul, modularWeight_mul, mul_comm]
  rw [h₃]
  change (modularCharacter x : ℝ) • (modularWeight x⁻¹ • ∫ z, modularWeight z • q z ∂μ) = _
  rw [smul_smul, ← modularWeight_sq, mul_assoc, modularWeight_mul_inv, mul_one]

variable {Y : Type w} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [ProperSMul G Y] (c : Cutoff μ Y)
  {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (θ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] (K →L[ℂ] K))

omit [InnerRegular μ] [SFinite μ] [T2Space Y] [LocallyCompactSpace Y] [CompleteSpace K] in
theorem dense_compactlySupported_lp :
    Dense {F : Lp K 2 μ | ∃ f : G → K, Continuous f ∧ HasCompactSupport f ∧ (F : G → K) =ᵐ[μ] f} := by
  intro F
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨f, hs, he, hc, hm⟩ := (Lp.memLp F).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal (ε / 2)) (by positivity)
  refine ⟨hm.toLp f, ⟨f, hc, hs, hm.coeFn_toLp⟩, ?_⟩
  rw [dist_comm, Lp.dist_def]
  refine lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le ?_) (half_lt_self hε)
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_) ((eLpNorm_sub_comm _ _ _ _).trans_le he)
  exact hm.coeFn_toLp.sub (EventuallyEq.refl _ _)

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  (γ : IsometricAction ℂ G A) [γ.StronglyContinuous]
  (σ : A →ₙₐ[ℂ] (K →L[ℂ] K)) (hσ : ∀ a, ‖σ a‖ ≤ ‖a‖)

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem inner_integratedHaar_eq (L : K →L[ℂ] K) (hL : ∀ f, Commute (θ f) L)
    (f : Lp A 1 μ)
    (hf : ∀ᵐ g ∂μ, ∀ x : G, σ (γ x⁻¹ (f g)) =
      (modularWeight g : ℂ) • (θ (cutoffRootAt c x * cutoffRootAt c (g⁻¹ * x)) * L))
    {a b : G → K} (ha : Continuous a) (has : HasCompactSupport a) (hb : Continuous b)
    (hbs : HasCompactSupport b) (F F' : Lp K 2 μ) (hF : (F : G → K) =ᵐ[μ] a)
    (hF' : (F' : G → K) =ᵐ[μ] b) :
    ⟪F', (haarRegularCovariant γ μ σ hσ).integratedHaar μ f F⟫_ℂ =
      ⟪F', cutoffIsometry c θ (L (adjoint (cutoffIsometry c θ) F))⟫_ℂ := by
  let P := haarRegularCovariant γ μ σ hσ
  let Φ (x : G) : K := θ (cutoffRootAt c x) (a x)
  let Ψ (x : G) : K := θ (cutoffRootAt c x) (b x)
  have hroot : Continuous fun x => representationCLM θ (cutoffRootAt c x) :=
    (representationCLM θ).continuous.comp (continuous_cutoffRootAt c)
  have hΦ : Continuous Φ := hroot.clm_apply ha
  have hΨ : Continuous Ψ := hroot.clm_apply hb
  have hΦs : HasCompactSupport Φ := has.mono fun x hx h => hx (by
    change θ (cutoffRootAt c x) (a x) = 0
    rw [h, map_zero])
  have hΨs : HasCompactSupport Ψ := hbs.mono fun x hx h => hx (by
    change θ (cutoffRootAt c x) (b x) = 0
    rw [h, map_zero])
  let k (g x : G) : ℂ := (modularWeight g : ℂ) * ⟪Ψ x, L (Φ (g⁻¹ * x))⟫_ℂ
  have hk : Continuous (Function.uncurry k) :=
    (Complex.continuous_ofReal.comp (continuous_modularWeight.comp continuous_fst)).mul
      ((hΨ.comp continuous_snd).inner
        (L.continuous.comp (hΦ.comp (continuous_fst.inv.mul continuous_snd))))
  have hks : HasCompactSupport (Function.uncurry k) := by
    refine HasCompactSupport.intro
      ((hΨs.isCompact.mul hΦs.isCompact.inv).prod hΨs.isCompact) fun z hz => ?_
    change (modularWeight z.1 : ℂ) * ⟪Ψ z.2, L (Φ (z.1⁻¹ * z.2))⟫_ℂ = 0
    by_cases h₁ : z.2 ∈ tsupport Ψ
    · have h₂ : z.1⁻¹ * z.2 ∉ tsupport Φ := fun h => hz ⟨by
        have h' : z.2 * (z.1⁻¹ * z.2)⁻¹ ∈ tsupport Ψ * (tsupport Φ)⁻¹ :=
          mul_mem_mul h₁ (inv_mem_inv.mpr h)
        rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h', h₁⟩
      rw [image_eq_zero_of_notMem_tsupport h₂, map_zero, inner_zero_right, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h₁, inner_zero_left, mul_zero]
  have hki : Integrable (Function.uncurry k) (μ.prod μ) := hk.integrable_of_hasCompactSupport hks
  have hterm : ∀ᵐ g ∂μ, ⟪F', P.homogeneous g (f g) F⟫_ℂ = ∫ x, k g x ∂μ := by
    filter_upwards [hf] with g hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have hshift : (haarRegularShift (𝕜 := ℂ) μ g F : G → K) =ᵐ[μ] fun x => a (g⁻¹ * x) :=
      (haarRegularShift_ae (𝕜 := ℂ) μ g F).trans
        ((measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp hF)
    have hdiag : (P.homogeneous g (f g) F : G → K) =ᵐ[μ]
        fun x => σ (γ x⁻¹ (f g)) (haarRegularShift (𝕜 := ℂ) μ g F x) :=
      haarRegularDiagonal_ae γ μ σ hσ (f g) (haarRegularShift (𝕜 := ℂ) μ g F)
    filter_upwards [hF', hdiag, hshift] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, hg x]
    change ⟪b x, (modularWeight g : ℂ) • θ (cutoffRootAt c x * cutoffRootAt c (g⁻¹ * x))
      (L (a (g⁻¹ * x)))⟫_ℂ = (modularWeight g : ℂ) * ⟪Ψ x, L (Φ (g⁻¹ * x))⟫_ℂ
    have hcomm : θ (cutoffRootAt c (g⁻¹ * x)) (L (a (g⁻¹ * x))) = L (Φ (g⁻¹ * x)) :=
      DFunLike.congr_fun (hL (cutoffRootAt c (g⁻¹ * x))).eq (a (g⁻¹ * x))
    rw [inner_smul_right, map_mul θ, mul_apply_eq_comp, hcomm, ← inner_representation_root]
  have hlhs : ⟪F', P.integratedHaar μ f F⟫_ℂ = ∫ g, ∫ x, k g x ∂μ ∂μ := by
    rw [CovariantRepresentation.integratedHaar_apply,
      ← integral_inner (P.integrable_homogeneous_apply μ (L1.integrable_coeFn f) F)]
    exact integral_congr_ae hterm
  have hΦi : Integrable (fun z => modularWeight z • Φ z) μ :=
    (continuous_modularWeight.smul hΦ).integrable_of_hasCompactSupport hΦs.smul_left
  have hadj : adjoint (cutoffIsometry c θ) F = ∫ z, modularWeight z • Φ z ∂μ := by
    rw [adjoint_cutoffIsometry_apply c θ ha has F hF]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact (Complex.coe_smul _ _)
  have hinner (x : G) : ∫ g, k g x ∂μ =
      (modularWeight x : ℂ) * ⟪Ψ x, L (adjoint (cutoffIsometry c θ) F)⟫_ℂ := by
    have hgi : Integrable (fun g => modularWeight g • Φ (g⁻¹ * x)) μ := by
      refine (continuous_modularWeight.smul
        (hΦ.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro ((isCompact_singleton (x := x)).mul hΦs.isCompact.inv)
        fun g hg => ?_
      have h₂ : g⁻¹ * x ∉ tsupport Φ := fun h => hg (by
        have h' : x * (g⁻¹ * x)⁻¹ ∈ ({x} : Set G) * (tsupport Φ)⁻¹ :=
          mul_mem_mul rfl (inv_mem_inv.mpr h)
        rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h')
      change modularWeight g • Φ (g⁻¹ * x) = 0
      rw [image_eq_zero_of_notMem_tsupport h₂, smul_zero]
    let M : K →L[ℂ] ℂ := (innerSL ℂ (Ψ x)).comp L
    have h₁ : ∫ g, k g x ∂μ = M (∫ g, modularWeight g • Φ (g⁻¹ * x) ∂μ) := by
      rw [← M.integral_comp_comm hgi]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      change (modularWeight g : ℂ) * ⟪Ψ x, L (Φ (g⁻¹ * x))⟫_ℂ =
        ⟪Ψ x, L (modularWeight g • Φ (g⁻¹ * x))⟫_ℂ
      rw [← Complex.coe_smul, map_smul, inner_smul_right]
    rw [h₁, integral_comp_inv_mulRight_weight, ← hadj, ← Complex.coe_smul, map_smul]
    rfl
  rw [hlhs, integral_integral_swap hki, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF', cutoffIsometry_ae c θ (L (adjoint (cutoffIsometry c θ) F))] with x h₁ h₂
  rw [hinner, h₁, h₂, cutoffColumn, inner_smul_right, ← inner_representation_root]

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem integratedHaar_eq_cutoffIsometry (L : K →L[ℂ] K) (hL : ∀ f, Commute (θ f) L)
    (f : Lp A 1 μ)
    (hf : ∀ᵐ g ∂μ, ∀ x : G, σ (γ x⁻¹ (f g)) =
      (modularWeight g : ℂ) • (θ (cutoffRootAt c x * cutoffRootAt c (g⁻¹ * x)) * L)) :
    (haarRegularCovariant γ μ σ hσ).integratedHaar μ f =
      (cutoffIsometry c θ).comp (L.comp (adjoint (cutoffIsometry c θ))) := by
  refine ContinuousLinearMap.ext_on (dense_compactlySupported_lp.mono Submodule.subset_span) ?_
  rintro F ⟨a, ha, has, hF⟩
  refine dense_compactlySupported_lp.eq_of_inner_left (𝕜 := ℂ) fun F' hF' => ?_
  obtain ⟨b, hb, hbs, hF'⟩ := hF'
  have h := inner_integratedHaar_eq c θ γ σ hσ L hL f hf ha has hb hbs F F' hF hF'
  have h' := congrArg (starRingEnd ℂ) h
  rw [inner_conj_symm, inner_conj_symm] at h'
  exact h'

end Bost.Criterion.Gamma
