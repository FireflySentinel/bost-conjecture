module

public import Bost.Criterion.Gamma.CornerKernel
public import Bost.Criterion.Gamma.CornerSourceIso

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Pointwise ZeroAtInfty CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.TopSide

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

theorem kernel_integratedHaar {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y]
    [ProperSMul G Y] (θ : CentralAction D Y) (c : Cutoff μ Y)
    (b : G → D.alg.carrier) (hb : Continuous b) (hbc : HasCompactSupport b)
    (C : Set G) (hC : IsCompact C)
    (hbC : ∀ s ∉ C, ∀ g, (θ.hom (cutoffRoot c)).fst (D.alg.action s⁻¹ (b g)) = 0)
    (K : Obj.{max u v} ℂ G)
    (σ' : K.alg.carrier →⋆ₙₐ[ℂ] (cornerHilbert μ D →L[ℂ] cornerHilbert μ D))
    (t : Regular.Space μ D →L[ℂ] K.alg.carrier)
    (ht : ∀ (ζ : Lp D.alg.carrier 2 μ) (w : cornerHilbert μ D),
      σ' (t (Regular.columnIn μ D ζ)) w =
        cornerFirst μ D (columnValue μ D (adjoint (cornerSecond μ D) w) ζ))
    (hte : ∀ (g : G) (x : Regular.Space μ D),
      K.alg.action g (t x) = t (Regular.actCLM μ D g x))
    (f : Lp D.alg.carrier 1 μ) (hf : (f : G → D.alg.carrier) =ᵐ[μ] b)
    (T : Lp K.alg.carrier 1 μ)
    (hT : (T : G → K.alg.carrier) =ᵐ[μ]
      fun g => t (Regular.columnIn μ D (kernelVector μ D θ c b hb hbc g))) :
    (haarRegularCovariant K.alg.action μ σ'.toNonUnitalAlgHom
        (NonUnitalStarAlgHom.norm_apply_le σ')).integratedHaar μ T =
      ((cutoffIsometry c (cornerCentral μ D θ)).comp (cornerFirst μ D)).comp
        ((cornerRegular μ D (universalRegularHaarComparison D.alg.action μ
          (show HaarCrossedProduct D.alg.action μ from f))).comp (sourceCoisometry μ D)) := by
  let P := haarRegularCovariant K.alg.action μ σ'.toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le σ')
  let lam := cornerRegular μ D (universalRegularHaarComparison D.alg.action μ
    (show HaarCrossedProduct D.alg.action μ from f))
  let V := cutoffIsometry c (cornerCentral μ D θ)
  let τ (g : G) : K.alg.carrier :=
    t (Regular.columnIn μ D (kernelVector μ D θ c b hb hbc g))
  have hτ : Continuous τ :=
    t.continuous.comp ((Regular.columnIn μ D).continuous.comp
      (continuous_kernelVector μ D θ c b hb hbc))
  have hτc : HasCompactSupport τ :=
    (compactSupport_kernelVector μ D θ c b hb hbc C hC hbC).comp_left
      (g := fun ζ => t (Regular.columnIn μ D ζ)) (by rw [map_zero, map_zero])
  refine ContinuousLinearMap.ext fun F₀ => ?_
  refine congrFun (Continuous.ext_on (dense_compactlySupported_lp (μ := μ))
    (P.integratedHaar μ T).continuous ((V.comp (cornerFirst μ D)).comp
      (lam.comp (sourceCoisometry μ D))).continuous ?_) F₀
  rintro F ⟨Fr, hFr, hFrc, hF⟩
  refine (dense_compactlySupported_lp (μ := μ)).eq_of_inner_right ℂ fun F' hF'm => ?_
  obtain ⟨F'r, hF'r, hF'rc, hF'⟩ := hF'm
  let a (y : G) : essentialHilbert D := adjoint (cornerSecond μ D) (Fr y)
  have ha : Continuous a := (adjoint (cornerSecond μ D)).continuous.comp hFr
  have hac : HasCompactSupport a := hFrc.comp_left (g := fun z => adjoint (cornerSecond μ D) z)
    (map_zero _)
  let Z := sourceCoisometry μ D F
  have hZ : (Z : G → essentialHilbert D) =ᵐ[μ] a := by
    filter_upwards [(adjoint (cornerSecond μ D)).coeFn_compLpL (p := 2) (μ := μ) F, hF]
      with y h₁ h₂
    exact h₁.trans (congrArg _ h₂)
  let k (g x : G) : ℂ := ⟪F'r x, σ' (K.alg.action x⁻¹ (τ g)) (Fr (g⁻¹ * x))⟫_ℂ
  have hk : Continuous (Function.uncurry k) :=
    (hF'r.comp continuous_snd).inner
      (((continuous_nonUnitalCStarHom σ').comp
        ((IsometricAction.continuous_uncurry K.alg.action).comp
          (continuous_snd.inv.prodMk (hτ.comp continuous_fst)))).clm_apply
        (hFr.comp (continuous_fst.inv.mul continuous_snd)))
  have hks : HasCompactSupport (Function.uncurry k) := by
    refine HasCompactSupport.intro
      ((hF'rc.isCompact.mul hFrc.isCompact.inv).prod hF'rc.isCompact) fun z hz => ?_
    change ⟪F'r z.2, σ' (K.alg.action z.2⁻¹ (τ z.1)) (Fr (z.1⁻¹ * z.2))⟫_ℂ = 0
    by_cases h₁ : z.2 ∈ tsupport F'r
    · have h₂ : z.1⁻¹ * z.2 ∉ tsupport Fr := fun h => hz ⟨by
        have h' : z.2 * (z.1⁻¹ * z.2)⁻¹ ∈ tsupport F'r * (tsupport Fr)⁻¹ :=
          mul_mem_mul h₁ (inv_mem_inv.mpr h)
        rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h', h₁⟩
      rw [image_eq_zero_of_notMem_tsupport h₂, map_zero, inner_zero_right]
    · rw [image_eq_zero_of_notMem_tsupport h₁, inner_zero_left]
  have hstep (g x : G) : σ' (K.alg.action x⁻¹ (τ g)) (Fr (g⁻¹ * x)) =
      (modularWeight x : ℂ) • cornerCentral μ D θ (cutoffRootAt c x)
        (cornerFirst μ D (orbitColumn μ D b hb hbc a x g)) := by
    have h₁ : K.alg.action x⁻¹ (τ g) = t (Regular.columnIn μ D ((modularWeight x : ℂ) •
        Regular.multiply μ D (θ.hom (cutoffRootAt c x)) (orbitVector μ D b hb hbc x g))) :=
      (hte x⁻¹ _).trans (congrArg t ((Regular.actCLM_columnIn μ D x⁻¹ _).trans
        (congrArg (Regular.columnIn μ D) (translate_kernelVector μ D θ c b hb hbc x g))))
    refine (congrArg (fun z => σ' z (Fr (g⁻¹ * x))) h₁).trans ((ht _ _).trans ?_)
    refine (congrArg (cornerFirst μ D) ((columnValue μ D (a (g⁻¹ * x))).map_smul _ _)).trans
      (((cornerFirst μ D).map_smul _ _).trans (congrArg ((modularWeight x : ℂ) • ·) ?_))
    exact (cornerCentral_column μ D θ (cutoffRootAt c x) (orbitVector μ D b hb hbc x g)
      (a (g⁻¹ * x))).symm
  have hx (x : G) : ∫ g, k g x ∂μ = ⟪F'r x, (modularWeight x : ℂ) •
      cornerCentral μ D θ (cutoffRootAt c x) (cornerFirst μ D (lam Z))⟫_ℂ := by
    let Φ : Lp (essentialHilbert D) 2 μ →L[ℂ] ℂ := (innerSL ℂ (F'r x)).comp
      ((modularWeight x : ℂ) • (cornerCentral μ D θ (cutoffRootAt c x)).comp (cornerFirst μ D))
    have hi : Integrable (fun g => orbitColumn μ D b hb hbc a x g) μ :=
      (continuous_orbitColumn μ D b hb hbc a ha x).integrable_of_hasCompactSupport
        (compactSupport_orbitColumn μ D b hb hbc a hac x)
    have h₁ : ∫ g, k g x ∂μ = ∫ g, Φ (orbitColumn μ D b hb hbc a x g) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun g =>
        congrArg (fun z => ⟪F'r x, z⟫_ℂ) (hstep g x))
    rw [h₁, Φ.integral_comp_comm hi,
      integral_orbitColumn μ D b hb hbc a ha hac f hf Z hZ x]
    rfl
  have hlhs : ⟪F', P.integratedHaar μ T F⟫_ℂ = ∫ g, ∫ x, k g x ∂μ ∂μ := by
    rw [CovariantRepresentation.integratedHaar_apply,
      ← integral_inner (P.integrable_homogeneous_apply μ (L1.integrable_coeFn T) F)]
    refine integral_congr_ae ?_
    filter_upwards [hT] with g hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have hshift : (haarRegularShift (𝕜 := ℂ) μ g F : G → cornerHilbert μ D) =ᵐ[μ]
        fun x => Fr (g⁻¹ * x) :=
      (haarRegularShift_ae (𝕜 := ℂ) μ g F).trans
        ((measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp hF)
    have hdiag : (P.homogeneous g (T g) F : G → cornerHilbert μ D) =ᵐ[μ]
        fun x => σ' (K.alg.action x⁻¹ (T g)) (haarRegularShift (𝕜 := ℂ) μ g F x) :=
      haarRegularDiagonal_ae K.alg.action μ σ'.toNonUnitalAlgHom
        (NonUnitalStarAlgHom.norm_apply_le σ') (T g) (haarRegularShift (𝕜 := ℂ) μ g F)
    filter_upwards [hF', hdiag, hshift] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, hg]
  have hrhs : ∫ x, ⟪F'r x, (modularWeight x : ℂ) •
      cornerCentral μ D θ (cutoffRootAt c x) (cornerFirst μ D (lam Z))⟫_ℂ ∂μ =
      ⟪F', V (cornerFirst μ D (lam Z))⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF', cutoffIsometry_ae c (cornerCentral μ D θ) (cornerFirst μ D (lam Z))]
      with x h₁ h₂
    rw [h₁, h₂]
    rfl
  change ⟪F', P.integratedHaar μ T F⟫_ℂ = ⟪F', V (cornerFirst μ D (lam Z))⟫_ℂ
  rw [hlhs, integral_integral_swap (hk.integrable_of_hasCompactSupport hks), ← hrhs]
  exact integral_congr_ae (Eventually.of_forall hx)

end Bost.Criterion.Gamma
