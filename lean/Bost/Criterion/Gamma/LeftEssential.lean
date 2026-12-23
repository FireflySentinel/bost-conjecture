module

public import Bost.Criterion.Gamma.CompactAll
public import Bost.Criterion.Gamma.JointAction
public import Bost.Criterion.Gamma.DenseColumns

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)

local notation "B" => D.alg.carrier
local notation "L2" => Lp D.alg.carrier 2 μ

local instance leftEssentialCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ
local instance leftEssentialOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance leftEssentialStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [SecondCountableTopology G] [LocallyCompactSpace G] [μ.InnerRegular] [SFinite μ] in
theorem exists_diagonal_close (f : G → B) (hf : Continuous f) (hc : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : B, ‖diagonal μ D e (lpOf μ D f hf hc) - lpOf μ D f hf hc‖ < ε := by
  let C := tsupport f
  have hC : IsCompact C := hc
  let w : G → B := fun t => star (D.alg.action t (f t))
  have hw : Continuous w := ((continuous_action_uncurry D).comp
    (continuous_id.prodMk hf)).star
  let δ := ε / (Real.sqrt (μ.real C) + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨e, _, he⟩ := exists_unit_uniform D (hC.image hw) (half_pos hδ)
  refine ⟨star e, ?_⟩
  have hb : ∀ᵐ t ∂μ, ‖(diagonal μ D (star e) (lpOf μ D f hf hc) - lpOf μ D f hf hc : L2) t‖ ≤
      C.indicator (fun _ => δ/2) t := by
    filter_upwards [Lp.coeFn_sub (diagonal μ D (star e) (lpOf μ D f hf hc)) (lpOf μ D f hf hc),
      diagonalValue_ae μ D (star e) (lpOf μ D f hf hc), lpOf_ae μ D f hf hc] with t h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, diagonal_apply, h₂, h₃]
    by_cases ht : t ∈ C
    swap
    · rw [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport ht, mul_zero, sub_zero,
        norm_zero]
    rw [indicator_of_mem ht]
    have h₄ : D.alg.action t⁻¹ (star e) * f t - f t =
        D.alg.action t⁻¹ (star e * D.alg.action t (f t) - D.alg.action t (f t)) := by
      have hb : D.alg.action t⁻¹ (D.alg.action t (f t)) = f t := by
        rw [← D.alg.action.mul_apply, inv_mul_cancel, D.alg.action.one_apply]
      have hm : D.alg.action t⁻¹ (star e * D.alg.action t (f t)) =
          D.alg.action t⁻¹ (star e) * f t := by
        refine (map_mul (D.alg.action.toMonoidHom t⁻¹) _ _).trans ?_
        exact congrArg (D.alg.action t⁻¹ (star e) * ·) hb
      have hs := map_sub (D.alg.action.toMonoidHom t⁻¹) (star e * D.alg.action t (f t))
        (D.alg.action t (f t))
      change D.alg.action t⁻¹ (star e * D.alg.action t (f t) - D.alg.action t (f t)) =
        D.alg.action t⁻¹ (star e * D.alg.action t (f t)) -
          D.alg.action t⁻¹ (D.alg.action t (f t)) at hs
      rw [hs, hm, hb]
    rw [h₄, D.alg.action.norm_apply]
    have h₅ : star (star e * D.alg.action t (f t) - D.alg.action t (f t)) = w t * e - w t := by
      rw [star_sub, star_mul, star_star]
    rw [← norm_star, h₅]
    exact he _ ⟨t, ht, rfl⟩
  refine (norm_lp_le_of_support μ D hC _ (half_pos hδ).le hb).trans_lt ?_
  have h : δ * (Real.sqrt (μ.real C) + 1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith [Real.sqrt_nonneg (μ.real C)]

omit [μ.InnerRegular] [SFinite μ] in
theorem exists_bump {U : Set G} (hU : U ∈ 𝓝 (1:G)) :
    ∃ u : G → ℂ, ∃ (_ : Continuous u) (_ : HasCompactSupport u),
      (∫ g, u g ∂μ) = 1 ∧ (∫ g, ‖u g‖ ∂μ) = 1 ∧ ∀ g ∉ U, u g = 0 := by
  obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.mp hU
  obtain ⟨f, hf1, hf0, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1:G))) hVo.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr h1V))
  have hfn : (f : G → ℝ) 1 ≠ 0 := by
    rw [hf1 (mem_singleton 1)]
    exact one_ne_zero
  have hpos : 0 < ∫ g, f g ∂μ :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hfc (fun g => (hf01 g).1) hfn
  let c := ∫ g, f g ∂μ
  let u : G → ℂ := fun g => ((f g / c : ℝ) : ℂ)
  have hu : Continuous u := Complex.continuous_ofReal.comp (f.continuous.div_const c)
  have huc : HasCompactSupport u :=
    (hfc.comp_left (g := fun r : ℝ => ((r / c : ℝ) : ℂ)) (by rw [zero_div, Complex.ofReal_zero]))
  have hint : (∫ g, f g / c ∂μ) = 1 := by
    rw [integral_div]
    exact div_self hpos.ne'
  refine ⟨u, hu, huc, ?_, ?_, fun g hg => ?_⟩
  · change (∫ g, ((f g / c : ℝ) : ℂ) ∂μ) = 1
    rw [integral_complex_ofReal, hint, Complex.ofReal_one]
  · refine (integral_congr_ae (Eventually.of_forall fun g => ?_)).trans hint
    change ‖((f g / c : ℝ) : ℂ)‖ = f g / c
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hf01 g).1 hpos.le)]
  · have h : f g = 0 := hf0 (fun h => hg (hVU h))
    change ((f g / c : ℝ) : ℂ) = 0
    rw [h, zero_div, Complex.ofReal_zero]

theorem dense_span_leftOp :
    Dense (Submodule.span ℂ {v : Space μ D | ∃ x S, leftOp μ D x S = v} : Set (Space μ D)) := by
  let N := (Submodule.span ℂ {v : Space μ D | ∃ x S, leftOp μ D x S = v}).topologicalClosure
  have hN : ∀ (f : G → B) (hf : Continuous f) (hc : HasCompactSupport f),
      columnIn μ D (lpOf μ D f hf hc) ∈ N := by
    intro f hf hc
    let ζ := lpOf μ D f hf hc
    refine (Submodule.isClosed_topologicalClosure _).closure_subset
      (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    obtain ⟨e, he⟩ := exists_diagonal_close μ D f hf hc (half_pos hε)
    let δ := ε / 2 / (‖diagonal μ D e‖ + 1)
    have hδ : 0 < δ := by positivity
    have hU : {g : G | ‖shift μ D g ζ - ζ‖ < δ} ∈ 𝓝 (1:G) := by
      have h := Metric.tendsto_nhds.mp ((continuous_shift μ D ζ).tendsto 1) δ hδ
      have h1 : shift μ D 1 ζ = ζ := by
        apply Lp.ext
        filter_upwards [shift_ae μ D 1 ζ] with t ht
        rw [ht, inv_one, one_mul]
      refine h.mono fun g hg => ?_
      rwa [h1, dist_eq_norm] at hg
    obtain ⟨u, hu, huc, hu1, hun, hu0⟩ := exists_bump μ hU
    let c := tensorL1 μ D u hu huc e
    let x := universalRegularHaarComparison D.alg.action μ
      (show HaarCrossedProduct D.alg.action μ from c)
    refine ⟨leftOp μ D x (columnIn μ D ζ),
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, _, rfl⟩), ?_⟩
    have hui : Integrable u μ := hu.integrable_of_hasCompactSupport huc
    have hint : Integrable (fun g => u g • diagonal μ D e (shift μ D g ζ)) μ :=
      (hu.smul ((diagonal μ D e).continuous.comp
        (continuous_shift μ D ζ))).integrable_of_hasCompactSupport huc.smul_right
    have hx : leftOp μ D x (columnIn μ D ζ) =
        columnIn μ D (∫ g, u g • diagonal μ D e (shift μ D g ζ) ∂μ) := by
      rw [leftOp_comparison_columnIn, ← (columnIn μ D).integral_comp_comm hint]
      refine integral_congr_ae ?_
      filter_upwards [tensorL1_ae μ D u hu huc e] with g hg
      rw [show c g = u g • e from hg, map_smul, _root_.smul_apply]
    have hd : ‖(∫ g, u g • diagonal μ D e (shift μ D g ζ) ∂μ) - diagonal μ D e ζ‖ ≤ ε/2 := by
      have h₁ : diagonal μ D e ζ = ∫ g, u g • diagonal μ D e ζ ∂μ := by
        rw [integral_smul_const, hu1, one_smul]
      have h₂ : (∫ g, u g • diagonal μ D e (shift μ D g ζ) ∂μ) - diagonal μ D e ζ =
          ∫ g, (u g • diagonal μ D e (shift μ D g ζ) - u g • diagonal μ D e ζ) ∂μ := by
        conv_lhs => rw [h₁]
        exact (integral_sub hint (hui.smul_const _)).symm
      rw [h₂]
      refine (norm_integral_le_of_norm_le (hui.norm.mul_const (ε/2))
        (Eventually.of_forall fun g => ?_)).trans_eq (by
          rw [integral_mul_const, hun, one_mul])
      rw [← smul_sub, ← map_sub, norm_smul]
      by_cases hg : u g = 0
      · rw [hg, norm_zero, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hgU : ‖shift μ D g ζ - ζ‖ < δ := by
        by_contra h
        exact hg (hu0 g h)
      refine ((diagonal μ D e).le_opNorm _).trans ?_
      have h₃ : δ * (‖diagonal μ D e‖ + 1) = ε/2 := div_mul_cancel₀ _ (by positivity)
      nlinarith [norm_nonneg (diagonal μ D e), norm_nonneg (shift μ D g ζ - ζ)]
    rw [dist_comm, dist_eq_norm, hx, ← map_sub]
    refine (norm_columnIn_le μ D _).trans_lt ?_
    refine (norm_sub_le_norm_sub_add_norm_sub _ (diagonal μ D e ζ) _).trans_lt ?_
    linarith
  intro S
  have h : ∀ T : Space μ D, T ∈ N := by
    intro T
    refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _)
      (dense_compactly_supported_columns μ D T)
    rintro _ ⟨f, hf, hc, rfl⟩
    exact hN f hf hc
  exact h S

end Bost.Criterion.Gamma.Regular
