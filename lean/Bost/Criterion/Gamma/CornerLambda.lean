module

public import Bost.Criterion.Gamma.CornerFamily
public import Bost.Criterion.Gamma.CornerRegular
public import Bost.Criterion.Gamma.CutoffIntegrated

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

variable (b : G → D.alg.carrier) (hb : Continuous b) (hbc : HasCompactSupport b)

include hb in
omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem continuous_orbitValue (x : G) :
    Continuous fun z : G × G => D.alg.action z.2⁻¹ (b (z.2 * x⁻¹ * z.1)) :=
  (IsometricAction.continuous_uncurry D.alg.action).comp
    (continuous_snd.inv.prodMk
      (hb.comp ((continuous_snd.mul continuous_const).mul continuous_fst)))

include hbc in
omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem compactSupport_orbitValue (x g : G) :
    HasCompactSupport fun t : G => D.alg.action t⁻¹ (b (t * x⁻¹ * g)) := by
  refine HasCompactSupport.intro (hbc.isCompact.mul (isCompact_singleton (x := (x⁻¹ * g)⁻¹)))
    fun t ht => ?_
  have h : t * x⁻¹ * g ∉ tsupport b := fun h => ht (by
    have h' : (t * x⁻¹ * g) * (x⁻¹ * g)⁻¹ ∈ tsupport b * {(x⁻¹ * g)⁻¹} :=
      mul_mem_mul h rfl
    rwa [show (t * x⁻¹ * g) * (x⁻¹ * g)⁻¹ = t by group] at h')
  rw [image_eq_zero_of_notMem_tsupport h, map_zero]

def orbitVector (x g : G) : Lp D.alg.carrier 2 μ :=
  Regular.lpOf μ D (fun t => D.alg.action t⁻¹ (b (t * x⁻¹ * g)))
    ((continuous_orbitValue D b hb x).comp (continuous_const.prodMk continuous_id))
    (compactSupport_orbitValue D b hbc x g)

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] [SFinite μ] in
theorem orbitVector_ae (x g : G) :
    (orbitVector μ D b hb hbc x g : G → D.alg.carrier) =ᵐ[μ]
      fun t => D.alg.action t⁻¹ (b (t * x⁻¹ * g)) :=
  Regular.lpOf_ae μ D _ _ _

omit [SecondCountableTopology G] [InnerRegular μ] [SFinite μ] in
theorem continuous_orbitVector (x : G) : Continuous fun g => orbitVector μ D b hb hbc x g := by
  refine continuous_lp_family μ D (fun g t => D.alg.action t⁻¹ (b (t * x⁻¹ * g)))
    (continuous_orbitValue D b hb x) _ (orbitVector_ae μ D b hb hbc x) fun g₀ => ?_
  obtain ⟨N, hN, hn⟩ := exists_compact_mem_nhds g₀
  refine ⟨N, hn, tsupport b * ((fun g => x⁻¹ * g) '' N)⁻¹,
    hbc.isCompact.mul (hN.image (continuous_const_mul _)).inv, fun g hg t ht => ?_⟩
  have h : t * x⁻¹ * g ∉ tsupport b := fun h => ht (by
    have h' : (t * x⁻¹ * g) * (x⁻¹ * g)⁻¹ ∈ tsupport b * ((fun g => x⁻¹ * g) '' N)⁻¹ :=
      mul_mem_mul h (inv_mem_inv.mpr ⟨g, hg, rfl⟩)
    rwa [show (t * x⁻¹ * g) * (x⁻¹ * g)⁻¹ = t by group] at h')
  rw [image_eq_zero_of_notMem_tsupport h, map_zero]

variable (a : G → essentialHilbert D) (ha : Continuous a) (hac : HasCompactSupport a)

def orbitColumn (x g : G) : Lp (essentialHilbert D) 2 μ :=
  columnBilin μ D (a (g⁻¹ * x)) (orbitVector μ D b hb hbc x g)

include ha in
omit [SecondCountableTopology G] [InnerRegular μ] [SFinite μ] in
theorem continuous_orbitColumn (x : G) : Continuous fun g => orbitColumn μ D b hb hbc a x g :=
  ((columnBilin μ D).continuous.comp (ha.comp (continuous_inv.mul continuous_const))).clm_apply
    (continuous_orbitVector μ D b hb hbc x)

include hac in
omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] [SFinite μ] in
theorem compactSupport_orbitColumn (x : G) :
    HasCompactSupport fun g => orbitColumn μ D b hb hbc a x g := by
  refine HasCompactSupport.intro ((isCompact_singleton (x := x)).mul hac.isCompact.inv)
    fun g hg => ?_
  have h : g⁻¹ * x ∉ tsupport a := fun h => hg (by
    have h' : x * (g⁻¹ * x)⁻¹ ∈ ({x} : Set G) * (tsupport a)⁻¹ :=
      mul_mem_mul rfl (inv_mem_inv.mpr h)
    rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h')
  rw [orbitColumn, image_eq_zero_of_notMem_tsupport h, map_zero, zero_apply]

include ha hac in
theorem integral_orbitColumn (f : Lp D.alg.carrier 1 μ) (hf : (f : G → D.alg.carrier) =ᵐ[μ] b)
    (Z : Lp (essentialHilbert D) 2 μ) (hZ : (Z : G → essentialHilbert D) =ᵐ[μ] a) (x : G) :
    ∫ g, orbitColumn μ D b hb hbc a x g ∂μ =
      cornerRegular μ D (universalRegularHaarComparison D.alg.action μ
        (show HaarCrossedProduct D.alg.action μ from f)) Z := by
  let P := haarRegularCovariant D.alg.action μ (essentialCoefficient D).toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D))
  have hi : Integrable (fun g => orbitColumn μ D b hb hbc a x g) μ :=
    (continuous_orbitColumn μ D b hb hbc a ha x).integrable_of_hasCompactSupport
      (compactSupport_orbitColumn μ D b hb hbc a hac x)
  have hr : cornerRegular μ D (universalRegularHaarComparison D.alg.action μ
      (show HaarCrossedProduct D.alg.action μ from f)) Z = ∫ g, P.homogeneous g (f g) Z ∂μ :=
    DFunLike.congr_fun (cornerRegular_comparison μ D
      (show HaarCrossedProduct D.alg.action μ from f)) Z
  rw [hr]
  have hpi : Integrable (fun g => P.homogeneous g (f g) Z) μ :=
    P.integrable_homogeneous_apply μ (L1.integrable_coeFn f) Z
  have key : ∀ Y : Lp (essentialHilbert D) 2 μ, (∃ y : G → essentialHilbert D, Continuous y ∧
      HasCompactSupport y ∧ (Y : G → essentialHilbert D) =ᵐ[μ] y) →
      ⟪Y, ∫ g, orbitColumn μ D b hb hbc a x g ∂μ⟫_ℂ = ⟪Y, ∫ g, P.homogeneous g (f g) Z ∂μ⟫_ℂ := by
    rintro Y ⟨y, hy, hyc, hY⟩
    let k (g t : G) : ℂ :=
      ⟪y t, essentialCLM D (D.alg.action t⁻¹ (b g)) (a (g⁻¹ * t))⟫_ℂ
    have hk : Continuous (Function.uncurry k) :=
      (hy.comp continuous_snd).inner
        (((essentialCLM D).continuous.comp ((IsometricAction.continuous_uncurry D.alg.action).comp
          (continuous_snd.inv.prodMk (hb.comp continuous_fst)))).clm_apply
          (ha.comp (continuous_fst.inv.mul continuous_snd)))
    have hks : HasCompactSupport (Function.uncurry k) := by
      refine HasCompactSupport.intro (hbc.isCompact.prod hyc.isCompact) fun z hz => ?_
      change ⟪y z.2, essentialCLM D (D.alg.action z.2⁻¹ (b z.1)) (a (z.1⁻¹ * z.2))⟫_ℂ = 0
      by_cases h : z.2 ∈ tsupport y
      · have h' : z.1 ∉ tsupport b := fun h' => hz ⟨h', h⟩
        rw [image_eq_zero_of_notMem_tsupport h', map_zero, map_zero, zero_apply, inner_zero_right]
      · rw [image_eq_zero_of_notMem_tsupport h, inner_zero_left]
    have hsub (g t : G) : k (t * x⁻¹ * g) t =
        ⟪y t, essentialCLM D (D.alg.action t⁻¹ (b (t * x⁻¹ * g))) (a (g⁻¹ * x))⟫_ℂ := by
      change ⟪y t, essentialCLM D (D.alg.action t⁻¹ (b (t * x⁻¹ * g)))
        (a ((t * x⁻¹ * g)⁻¹ * t))⟫_ℂ = _
      rw [show (t * x⁻¹ * g)⁻¹ * t = g⁻¹ * x by group]
    have hk' : Continuous (Function.uncurry fun g t => k (t * x⁻¹ * g) t) :=
      hk.comp (((continuous_snd.mul continuous_const).mul continuous_fst).prodMk continuous_snd)
    have hks' : HasCompactSupport (Function.uncurry fun g t => k (t * x⁻¹ * g) t) := by
      refine HasCompactSupport.intro
        (((isCompact_singleton (x := x)).mul hac.isCompact.inv).prod hyc.isCompact) fun z hz => ?_
      change k (z.2 * x⁻¹ * z.1) z.2 = 0
      rw [hsub]
      by_cases h : z.2 ∈ tsupport y
      · have h' : z.1⁻¹ * x ∉ tsupport a := fun h' => hz ⟨by
          have h'' : x * (z.1⁻¹ * x)⁻¹ ∈ ({x} : Set G) * (tsupport a)⁻¹ :=
            mul_mem_mul rfl (inv_mem_inv.mpr h')
          rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h'', h⟩
        rw [image_eq_zero_of_notMem_tsupport h', map_zero, inner_zero_right]
      · rw [image_eq_zero_of_notMem_tsupport h, inner_zero_left]
    have h₁ : ∀ g, ⟪Y, orbitColumn μ D b hb hbc a x g⟫_ℂ = ∫ t, k (t * x⁻¹ * g) t ∂μ := by
      intro g
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hY, columnValue_ae μ D (a (g⁻¹ * x)) (orbitVector μ D b hb hbc x g),
        orbitVector_ae μ D b hb hbc x g] with t e₁ e₂ e₃
      rw [e₁, hsub]
      change ⟪y t, columnValue μ D (a (g⁻¹ * x)) (orbitVector μ D b hb hbc x g) t⟫_ℂ = _
      rw [e₂, e₃]
      rfl
    have h₂ : ∀ᵐ g ∂μ, ⟪Y, P.homogeneous g (f g) Z⟫_ℂ = ∫ t, k g t ∂μ := by
      filter_upwards [hf] with g hg
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      have hshift : (haarRegularShift (𝕜 := ℂ) μ g Z : G → essentialHilbert D) =ᵐ[μ]
          fun t => a (g⁻¹ * t) :=
        (haarRegularShift_ae (𝕜 := ℂ) μ g Z).trans
          ((measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp hZ)
      have hdiag : (P.homogeneous g (f g) Z : G → essentialHilbert D) =ᵐ[μ]
          fun t => essentialCoefficient D (D.alg.action t⁻¹ (f g))
            (haarRegularShift (𝕜 := ℂ) μ g Z t) :=
        haarRegularDiagonal_ae D.alg.action μ (essentialCoefficient D).toNonUnitalAlgHom
          (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D)) (f g)
          (haarRegularShift (𝕜 := ℂ) μ g Z)
      filter_upwards [hY, hdiag, hshift] with t e₁ e₂ e₃
      rw [e₁, e₂, e₃, hg]
      rfl
    calc ⟪Y, ∫ g, orbitColumn μ D b hb hbc a x g ∂μ⟫_ℂ
        = ∫ g, ⟪Y, orbitColumn μ D b hb hbc a x g⟫_ℂ ∂μ := (integral_inner hi Y).symm
      _ = ∫ g, ∫ t, k (t * x⁻¹ * g) t ∂μ ∂μ := integral_congr_ae (Eventually.of_forall h₁)
      _ = ∫ t, ∫ g, k (t * x⁻¹ * g) t ∂μ ∂μ :=
        integral_integral_swap (hk'.integrable_of_hasCompactSupport hks')
      _ = ∫ t, ∫ g, k g t ∂μ ∂μ := integral_congr_ae (Eventually.of_forall fun t =>
        integral_mul_left_eq_self (μ := μ) (fun g => k g t) (t * x⁻¹))
      _ = ∫ g, ∫ t, k g t ∂μ ∂μ :=
        (integral_integral_swap (hk.integrable_of_hasCompactSupport hks)).symm
      _ = ∫ g, ⟪Y, P.homogeneous g (f g) Z⟫_ℂ ∂μ :=
        (integral_congr_ae h₂).symm
      _ = ⟪Y, ∫ g, P.homogeneous g (f g) Z ∂μ⟫_ℂ := integral_inner hpi Y
  refine (dense_compactlySupported_lp (μ := μ)).eq_of_inner_right ℂ fun Y hY => key Y hY

end Bost.Criterion.Gamma
