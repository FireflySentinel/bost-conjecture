module

public import Bost.Criterion.Gamma.ProperKernel

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set Topology
open scoped ENNReal NNReal ZeroAtInfty MultiplierAlgebra Pointwise

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)
  {Y : Type w} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [ProperSMul G Y] (θ : CentralAction D Y)

local notation "B" => D.alg.carrier
local notation "L2" => Lp D.alg.carrier 2 μ

local instance properCompactCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem multiplier_fst_mul (m : 𝓜(ℂ, B)) (a b : B) : m.fst (a * b) = m.fst a * b := by
  have h (z : B) : z * (m.fst (a * b) - m.fst a * b) = 0 := by
    rw [mul_sub, ← m.central, ← mul_assoc, ← mul_assoc, ← m.central, sub_self]
  exact sub_eq_zero.mp (star_mul_self_eq_zero.mp (h _))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [μ.InnerRegular] [SFinite μ] in
theorem memLp_tensor (u : G → ℂ) (hu : Continuous u) (huc : HasCompactSupport u) (b : B) :
    MemLp (fun g => u g • b) 1 μ :=
  (hu.smul continuous_const).memLp_of_hasCompactSupport
    (huc.smul_right (f' := fun _ : G => b))

def tensorL1 (u : G → ℂ) (hu : Continuous u) (huc : HasCompactSupport u) (b : B) : Lp B 1 μ :=
  (memLp_tensor μ D u hu huc b).toLp _

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [μ.InnerRegular] [SFinite μ] in
theorem tensorL1_ae (u : G → ℂ) (hu : Continuous u) (huc : HasCompactSupport u) (b : B) :
    (tensorL1 μ D u hu huc b : G → B) =ᵐ[μ] fun g => u g • b := MemLp.coeFn_toLp _

def operatorOfL1 (f : C₀(Y,ℂ)) (c : Lp B 1 μ) : Space μ D →L[ℂ] Space μ D :=
  (multiplyOp μ D (θ.hom f)).comp
    (leftOp μ D (universalRegularHaarComparison D.alg.action μ
      (show HaarCrossedProduct D.alg.action μ from c)))

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem operatorOfL1_tensor_compact (f h : C₀(Y,ℂ)) (hf : HasCompactSupport f)
    (hh : HasCompactSupport h) (u : G → ℂ) (hu : Continuous u) (huc : HasCompactSupport u) (d : B) :
    operatorOfL1 μ D θ f (tensorL1 μ D u hu huc ((θ.hom h).fst d)) ∈
      (coeffModule μ D).compactOperators := by
  let e := (θ.hom h).fst d
  let c := tensorL1 μ D u hu huc e
  let k₀ : G → B := fun t => (θ.hom f).fst (D.alg.action t⁻¹ e)
  have he : Continuous fun t : G => D.alg.action t⁻¹ e :=
    (IsometricAction.StronglyContinuous.continuous_orbit e :
      Continuous fun g : G => D.alg.action g e).comp continuous_inv
  have hk : Continuous k₀ := (θ.hom f).fst.continuous.comp he
  let C : Set G := Prod.fst '' ((fun p : G × Y => (p.1 • p.2, p.2)) ⁻¹' (tsupport h ×ˢ tsupport f))
  have hC : IsCompact C :=
    (ProperSMul.isProperMap_smul_pair.isCompact_preimage (hh.prod hf)).image continuous_fst
  have hk₀ (t : G) (ht : t ∉ C) : k₀ t = 0 := by
    let h' : C₀(Y,ℂ) := Analytic.translateZeroAtInfty t⁻¹ h
    have hh' (y : Y) : h' y = h (t • y) := by
      change h ((t⁻¹)⁻¹ • y) = h (t • y)
      rw [inv_inv]
    have hmul : f * h' = 0 := by
      apply ZeroAtInftyContinuousMap.ext
      intro y
      change f y * h' y = 0
      by_contra hne
      refine ht ⟨(t,y), ⟨?_, ?_⟩, rfl⟩
      · exact subset_closure (show h (t • y) ≠ 0 from hh' y ▸ right_ne_zero_of_mul hne)
      · exact subset_closure (left_ne_zero_of_mul hne)
    have h₁ : D.alg.action t⁻¹ e = (θ.hom h').fst (D.alg.action t⁻¹ d) :=
      (θ.equivariant t⁻¹ h h' (fun _ => rfl) d).symm
    change (θ.hom f).fst (D.alg.action t⁻¹ e) = 0
    rw [h₁]
    have h₂ : (θ.hom f).fst ((θ.hom h').fst (D.alg.action t⁻¹ d)) =
        (θ.hom (f * h')).fst (D.alg.action t⁻¹ d) := by
      rw [map_mul]
      rfl
    rw [h₂, hmul, map_zero]
    rfl
  let C' : Set G := (tsupport u)⁻¹ * C
  have hC' : IsCompact C' := (huc.inv).mul hC
  let w := convolutionWeight u
  have hw : Continuous fun z : G × G => w z.1 z.2 := continuous_convolutionWeight μ u hu
  have hw₀ (t : G) (ht : t ∈ C) (s : G) (hs : s ∉ C') : w t s = 0 := by
    have h : u (t * s⁻¹) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hus
      refine hs ⟨(t * s⁻¹)⁻¹, inv_mem_inv.mpr hus, t, ht, ?_⟩
      change (t * s⁻¹)⁻¹ * t = s
      rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
    change _ * u (t * s⁻¹) = 0
    rw [h, mul_zero]
  have hkc : HasCompactSupport k₀ := HasCompactSupport.intro hC hk₀
  obtain ⟨M, hM⟩ := hkc.exists_bound_of_continuous hk
  obtain ⟨W, hW⟩ := (hC.prod hC').exists_bound_of_continuousOn hw.continuousOn
  have hM' : 0 ≤ max M 0 := le_max_right _ _
  have hW' : 0 ≤ max W 0 := le_max_right _ _
  have hwb (t : G) (ht : t ∈ C) (s : G) : ‖w t s‖ ≤ max W 0 := by
    by_cases hs : s ∈ C'
    · exact (hW (t,s) ⟨ht,hs⟩).trans (le_max_left _ _)
    · rw [hw₀ t ht s hs, norm_zero]
      exact hW'
  have hwc (t : G) : Continuous (w t) := hw.comp (continuous_const.prodMk continuous_id)
  have hX (ξ : L2) : MemLp (fun t => k₀ t * ∫ s, w t s • ξ s ∂μ) 2 μ := by
    have hm : AEStronglyMeasurable (fun t => ∫ s, w t s • ξ s ∂μ) μ :=
      AEStronglyMeasurable.integral_prod_right' (μ := μ) (ν := μ)
        (f := fun z : G × G => w z.1 z.2 • ξ z.2)
        (hw.aestronglyMeasurable.smul ((Lp.aestronglyMeasurable ξ).comp_snd (μ := μ)))
    let M₁ := max M 0 * (Real.sqrt (μ.real C') * max W 0 * ‖columnIn μ D ξ‖)
    have h₁ : MemLp (C.indicator fun _ => M₁) 2 μ :=
      memLp_indicator_const 2 hC.isClosed.measurableSet.nullMeasurableSet M₁ (Or.inr (hC.measure_lt_top (μ := μ)).ne)
    refine h₁.of_le (hk.aestronglyMeasurable.mul hm) (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ C
    swap
    · rw [hk₀ t ht, zero_mul, norm_zero]
      exact norm_nonneg _
    rw [indicator_of_mem ht, Real.norm_of_nonneg (by positivity)]
    refine (norm_mul_le _ _).trans (mul_le_mul ((hM t).trans (le_max_left _ _)) ?_
      (norm_nonneg _) hM')
    exact norm_scalar_integral_le μ D hC' _ (hwc t) (hw₀ t ht) hW' (hwb t ht) ξ
  let K (ξ : L2) : L2 := (hX ξ).toLp _
  refine kernel_compact μ D _ K (fun ξ => ?_) k₀ hk hC hk₀ w hw hC' hw₀ (fun ξ => MemLp.coeFn_toLp _)
  refine eq_of_pair_columnIn μ D fun η => ?_
  let F (g : G) : L2 := multiply μ D (θ.hom f) (diagonal μ D (c g) (shift μ D g ξ))
  have hint := integrable_columnIn_integrand μ D c ξ
  have hT : operatorOfL1 μ D θ f c (columnIn μ D ξ) =
      ∫ g, multiplyOp μ D (θ.hom f)
        (columnIn μ D (diagonal μ D (c g) (shift μ D g ξ))) ∂μ := by
    change multiplyOp μ D (θ.hom f) (leftOp μ D (universalRegularHaarComparison D.alg.action μ
      (show HaarCrossedProduct D.alg.action μ from c)) (columnIn μ D ξ)) = _
    rw [leftOp_comparison_columnIn]
    exact ((multiplyOp μ D (θ.hom f)).integral_comp_comm hint).symm
  have hint' : Integrable (fun g => multiplyOp μ D (θ.hom f)
      (columnIn μ D (diagonal μ D (c g) (shift μ D g ξ)))) μ :=
    (multiplyOp μ D (θ.hom f)).integrable_comp hint
  change pair μ D (columnIn μ D η) (operatorOfL1 μ D θ f c (columnIn μ D ξ)) =
    pair μ D (columnIn μ D η) (columnIn μ D (K ξ))
  rw [hT, ← pairCLM_apply, ← (pairCLM μ D (columnIn μ D η)).integral_comp_comm hint',
    pair_columnIn]
  let H : G × G → B := fun z => u z.1 • (star (η z.2) * (k₀ z.2 * ξ (z.1⁻¹ * z.2)))
  have hui : Integrable u μ := hu.integrable_of_hasCompactSupport huc
  have hHm : AEStronglyMeasurable H (μ.prod μ) :=
    ((hu.comp continuous_fst).aestronglyMeasurable).smul
      ((continuous_star.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable η).comp_snd (μ := μ))).mul
        ((hk.comp continuous_snd).aestronglyMeasurable.mul (aestronglyMeasurable_shear μ D ξ)))
  have hHi : Integrable H (μ.prod μ) := by
    have h₁ : Integrable (fun s => ‖η s‖^2) μ := (Lp.memLp η).integrable_norm_pow two_ne_zero
    refine (((hui.norm.mul_prod h₁).add
      (integrable_convolution_bound μ D u hui ξ)).const_mul (max M 0)).mono' hHm
      (Eventually.of_forall fun z => ?_)
    change ‖u z.1 • (star (η z.2) * (k₀ z.2 * ξ (z.1⁻¹ * z.2)))‖ ≤
      max M 0 * (‖u z.1‖ * ‖η z.2‖^2 + ‖u z.1‖ * ‖ξ (z.1⁻¹ * z.2)‖^2)
    rw [norm_smul]
    have h₂ : ‖star (η z.2) * (k₀ z.2 * ξ (z.1⁻¹ * z.2))‖ ≤
        max M 0 * (‖η z.2‖^2 + ‖ξ (z.1⁻¹ * z.2)‖^2) := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right ((hM z.2).trans (le_max_left M 0)) (norm_nonneg _)))
        (norm_nonneg _)).trans ?_
      have h : ‖η z.2‖ * ‖ξ (z.1⁻¹ * z.2)‖ ≤ ‖η z.2‖^2 + ‖ξ (z.1⁻¹ * z.2)‖^2 := by
        nlinarith [sq_nonneg (‖η z.2‖ - ‖ξ (z.1⁻¹ * z.2)‖), norm_nonneg (η z.2),
          norm_nonneg (ξ (z.1⁻¹ * z.2))]
      calc ‖η z.2‖ * (max M 0 * ‖ξ (z.1⁻¹ * z.2)‖)
          = max M 0 * (‖η z.2‖ * ‖ξ (z.1⁻¹ * z.2)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h hM'
    exact (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans_eq (by ring)
  have h₁ : (∫ g, pairCLM μ D (columnIn μ D η) (multiplyOp μ D (θ.hom f)
      (columnIn μ D (diagonal μ D (c g) (shift μ D g ξ)))) ∂μ) = ∫ g, ∫ t, H (g,t) ∂μ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [tensorL1_ae μ D u hu huc e] with g hg
    rw [multiplyOp_columnIn, pairCLM_apply, pair_columnIn]
    refine integral_congr_ae ?_
    filter_upwards [multiply_ae μ D (θ.hom f) (diagonal μ D (c g) (shift μ D g ξ)),
      diagonalValue_ae μ D (c g) (shift μ D g ξ), shift_ae μ D g ξ] with t h₂ h₃ h₄
    change star (η t) * multiply μ D (θ.hom f) (diagonal μ D (c g) (shift μ D g ξ)) t =
      u g • (star (η t) * (k₀ t * ξ (g⁻¹ * t)))
    rw [h₂, diagonal_apply, h₃, h₄, show c g = u g • e from hg]
    have h₅ : D.alg.action t⁻¹ (u g • e) = u g • D.alg.action t⁻¹ e := D.alg.action.map_smul _ _ _
    rw [h₅, smul_mul_assoc, map_smul]
    rw [multiplier_fst_mul, mul_smul_comm]
  rw [h₁, integral_integral_swap hHi]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_convolution μ D u hu huc hC ξ,
    (MemLp.coeFn_toLp (hX ξ) : (K ξ : G → B) =ᵐ[μ] _)] with t ht hKt
  rw [hKt]
  change (∫ g, u g • (star (η t) * (k₀ t * ξ (g⁻¹ * t))) ∂μ) =
    star (η t) * (k₀ t * ∫ s, w t s • ξ s ∂μ)
  by_cases htC : t ∈ C
  swap
  · simp only [hk₀ t htC, zero_mul, mul_zero, smul_zero, integral_zero]
  rw [← integral_convolutionWeight μ u hu ξ (Lp.aestronglyMeasurable ξ) t, ← mul_assoc,
    ← ContinuousLinearMap.mul_apply' ℂ B (star (η t) * k₀ t),
    ← (ContinuousLinearMap.mul ℂ B (star (η t) * k₀ t)).integral_comp_comm (ht htC)]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  change _ = (star (η t) * k₀ t) * (u g • ξ (g⁻¹ * t))
  rw [mul_smul_comm, mul_assoc]

end Bost.Criterion.Gamma.Regular
