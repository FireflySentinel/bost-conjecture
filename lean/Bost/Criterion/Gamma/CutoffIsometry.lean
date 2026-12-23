module

public import Bost.TopSide.Cutoff
public import Bost.LocallyCompact.HaarInversion
public import Bost.LocallyCompact.RegularRepresentation
public import Definitions.LocallyCompact.C0Action
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Topology ContinuousLinearMap
open Bost.Analytic Bost.LocallyCompact Bost.TopSide
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty Pointwise

namespace Bost.Criterion.Gamma

universe v w z

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {Y : Type w} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [ProperSMul G Y]

variable {μ}

variable (c : Cutoff μ Y)

def cutoffRoot : C₀(Y,ℂ) :=
  ⟨⟨fun y => (Real.sqrt (c.function y) : ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp c.function.continuous)⟩,
    (c.compactSupport.comp_left (g := fun t => (Real.sqrt t : ℂ)) (by simp)).is_zero_at_infty⟩

def cutoffRootAt (x : G) : C₀(Y,ℂ) := zeroAtInftyAction (𝕜 := ℂ) x⁻¹ (cutoffRoot c)

def modularWeight (x : G) : ℝ := modularPower (-1/2) x

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modularWeight_sq (x : G) : modularWeight x * modularWeight x = (modularCharacter x : ℝ) := by
  rw [modularWeight, modularPower, ← Real.rpow_add (modularFunction_pos x),
    show (-1/2 : ℝ) + -1/2 = -1 by norm_num, Real.rpow_neg_one, modularFunction, map_inv,
    NNReal.coe_inv, inv_inv]

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modularWeight_mul (x y : G) : modularWeight (x * y) = modularWeight x * modularWeight y :=
  modularPower_mul _ _ _

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modularWeight_mul_inv (x : G) : modularWeight x * modularWeight x⁻¹ = 1 := by
  rw [← modularWeight_mul, mul_inv_cancel, modularWeight, modularPower, modularFunction_one,
    Real.one_rpow]

theorem continuous_modularWeight : Continuous (modularWeight (G := G)) :=
  continuous_modularPower_right _

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G]
  [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] [T2Space Y] [LocallyCompactSpace Y] [ProperSMul G Y] in
theorem cutoffRootAt_apply (x : G) (y : Y) :
    cutoffRootAt c x y = (Real.sqrt (c.function (x • y)) : ℂ) := by
  change (Real.sqrt (c.function (x⁻¹⁻¹ • y)) : ℂ) = _
  rw [inv_inv]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G]
  [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] [T2Space Y] [LocallyCompactSpace Y] [ProperSMul G Y] in
theorem cutoffRootAt_mul_apply (x x' : G) (y : Y) :
    (cutoffRootAt c x * cutoffRootAt c x') y =
      (Real.sqrt (c.function (x • y)) : ℂ) * (Real.sqrt (c.function (x' • y)) : ℂ) := by
  rw [ZeroAtInftyContinuousMap.mul_apply, cutoffRootAt_apply, cutoffRootAt_apply]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G]
  [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] [T2Space Y] [LocallyCompactSpace Y] [ProperSMul G Y] in
theorem cutoffRootAt_sq_apply (x : G) (y : Y) :
    (cutoffRootAt c x * cutoffRootAt c x) y = (c.function (x • y) : ℂ) := by
  rw [cutoffRootAt_mul_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (c.nonneg _)]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G]
  [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] [T2Space Y] [LocallyCompactSpace Y] [ProperSMul G Y] in
theorem star_cutoffRootAt (x : G) : star (cutoffRootAt c x) = cutoffRootAt c x := by
  ext y
  rw [ZeroAtInftyContinuousMap.star_apply, cutoffRootAt_apply]
  exact Complex.conj_ofReal _

omit [SecondCountableTopology G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ]
  [T2Space Y] [LocallyCompactSpace Y] [ProperSMul G Y] in
theorem continuous_cutoffRootAt : Continuous (cutoffRootAt c) :=
  (IsometricAction.StronglyContinuous.continuous_orbit (cutoffRoot c)).comp continuous_inv

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem integral_modularCharacter_cutoff (y : Y) :
    ∫⁻ x, ENNReal.ofReal ((modularCharacter x : ℝ) * c.function (x • y)) ∂μ = 1 := by
  have h := lintegral_modular_mul_comp_inv μ (q := fun g => ENNReal.ofReal (c.function (g⁻¹ • y)))
    (ENNReal.continuous_ofReal.comp (c.function.continuous.comp
      (continuous_inv.smul continuous_const))).aemeasurable
  have hr : ∫⁻ g, ENNReal.ofReal (c.function (g⁻¹ • y)) ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (c.integrable y)
      (Eventually.of_forall fun g => c.nonneg _), c.normalize, ENNReal.ofReal_one]
  refine Eq.trans (lintegral_congr fun x => ?_) (h.trans hr)
  rw [inv_inv, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rfl

section Operator

variable {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (θ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] (K →L[ℂ] K))

def cutoffColumn (η : K) (x : G) : K := (modularWeight x : ℂ) • θ (cutoffRootAt c x) η

def representationCLM : C₀(Y,ℂ) →L[ℂ] (K →L[ℂ] K) :=
  LinearMap.mkContinuous
    { toFun := θ
      map_add' := map_add θ
      map_smul' := map_smul θ }
    1 fun f => (NonUnitalStarAlgHom.norm_apply_le θ f).trans (one_mul _).ge

omit [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] [T2Space Y] [LocallyCompactSpace Y] [ProperSMul G Y] in
theorem continuous_cutoffColumn (η : K) : Continuous (cutoffColumn c θ η) :=
  (Complex.continuous_ofReal.comp continuous_modularWeight).smul
    (((representationCLM θ).continuous.comp (continuous_cutoffRootAt c)).clm_apply continuous_const)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G]
  [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] [T2Space Y] [LocallyCompactSpace Y] [ProperSMul G Y] in
theorem inner_representation_root (x : G) (η ξ : K) :
    ⟪θ (cutoffRootAt c x) η, ξ⟫_ℂ = ⟪η, θ (cutoffRootAt c x) ξ⟫_ℂ := by
  have h : adjoint (θ (cutoffRootAt c x)) = θ (cutoffRootAt c x) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_cutoffRootAt]
  conv_lhs => rw [← h]
  exact adjoint_inner_left _ _ _

omit [SecondCountableTopology G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ]
  [T2Space Y] [LocallyCompactSpace Y] [ProperSMul G Y] in
theorem inner_cutoffColumn (x : G) (η ξ : K) :
    ⟪cutoffColumn c θ η x, cutoffColumn c θ ξ x⟫_ℂ =
      ⟪η, θ (((modularCharacter x : ℝ) : ℂ) • (cutoffRootAt c x * cutoffRootAt c x)) ξ⟫_ℂ := by
  rw [cutoffColumn, cutoffColumn, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_representation_root, map_smul, _root_.smul_apply, inner_smul_right, map_mul,
    mul_apply_eq_comp, ← mul_assoc, ← Complex.ofReal_mul, modularWeight_sq]

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem setIntegral_cutoffColumn_le (η : K) {C : Set G} (hC : IsCompact C) :
    ∫ x in C, ‖cutoffColumn c θ η x‖^2 ∂μ ≤ ‖η‖^2 := by
  let f (x : G) : C₀(Y,ℂ) := ((modularCharacter x : ℝ) : ℂ) • (cutoffRootAt c x * cutoffRootAt c x)
  have hf : Continuous f := (Complex.continuous_ofReal.comp
    (NNReal.continuous_coe.comp (continuous_modularCharacter μ))).smul
      ((continuous_cutoffRootAt c).mul (continuous_cutoffRootAt c))
  have hi : IntegrableOn f C μ := hf.continuousOn.integrableOn_compact hC
  have hn : ‖∫ x in C, f x ∂μ‖ ≤ 1 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun y => ?_
    let e : C₀(Y,ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
      { toFun := fun g => g y
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 fun g => by
        rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact g.toBCF.norm_coe_le_norm y
    change ‖e (∫ x in C, f x ∂μ)‖ ≤ 1
    rw [← e.integral_comp_comm hi]
    have hv (x : G) : e (f x) = (((modularCharacter x : ℝ) * c.function (x • y) : ℝ) : ℂ) := by
      change ((modularCharacter x : ℝ) : ℂ) * (cutoffRootAt c x * cutoffRootAt c x) y = _
      rw [cutoffRootAt_sq_apply, Complex.ofReal_mul]
    simp only [hv]
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun x => mul_nonneg (NNReal.coe_nonneg _) (c.nonneg _))]
    have hm : AEStronglyMeasurable (fun x => (modularCharacter x : ℝ) * c.function (x • y))
        (μ.restrict C) :=
      ((NNReal.continuous_coe.comp (continuous_modularCharacter μ)).mul
        (c.function.continuous.comp (continuous_id.smul continuous_const))).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => mul_nonneg (NNReal.coe_nonneg _) (c.nonneg _)) hm]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one]
    exact (setLIntegral_le_lintegral _ _).trans_eq (integral_modularCharacter_cutoff c y)
  let L : C₀(Y,ℂ) →L[ℂ] ℂ := (innerSL ℂ η).comp
    ((ContinuousLinearMap.apply ℂ K η).comp (representationCLM θ))
  have he : ∫ x in C, ((‖cutoffColumn c θ η x‖^2 : ℝ) : ℂ) ∂μ = L (∫ x in C, f x ∂μ) := by
    rw [← L.integral_comp_comm hi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ((‖cutoffColumn c θ η x‖^2 : ℝ) : ℂ) = ⟪η, θ (f x) η⟫_ℂ
    rw [← inner_cutoffColumn, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [integral_complex_ofReal] at he
  have hr : ∫ x in C, ‖cutoffColumn c θ η x‖^2 ∂μ ≤ ‖L (∫ x in C, f x ∂μ)‖ := by
    rw [← he, Complex.norm_real]
    exact le_abs_self _
  refine hr.trans ((norm_inner_le_norm (𝕜 := ℂ) η (θ (∫ x in C, f x ∂μ) η)).trans ?_)
  rw [sq]
  refine mul_le_mul_of_nonneg_left (((θ (∫ x in C, f x ∂μ)).le_opNorm η).trans ?_) (norm_nonneg _)
  exact mul_le_of_le_one_left (norm_nonneg _) ((NonUnitalStarAlgHom.norm_apply_le θ _).trans hn)

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem lintegral_cutoffColumn_le (η : K) :
    ∫⁻ x, ‖cutoffColumn c θ η x‖ₑ^2 ∂μ ≤ ENNReal.ofReal (‖η‖^2) := by
  have hc : Continuous fun x => ‖cutoffColumn c θ η x‖^2 := (continuous_cutoffColumn c θ η).norm.pow 2
  have he (x : G) : ‖cutoffColumn c θ η x‖ₑ^2 = ENNReal.ofReal (‖cutoffColumn c θ η x‖^2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hs (x : G) : ⨆ n, (compactCovering G n).indicator (fun x => ‖cutoffColumn c θ η x‖ₑ^2) x =
      ‖cutoffColumn c θ η x‖ₑ^2 := by
    refine le_antisymm (iSup_le fun n => indicator_le_self _ _ x) ?_
    obtain ⟨n, hn⟩ := exists_mem_compactCovering x
    exact le_iSup_of_le n (indicator_of_mem hn (fun x => ‖cutoffColumn c θ η x‖ₑ^2)).ge
  rw [← lintegral_congr hs, lintegral_iSup]
  · refine iSup_le fun n => ?_
    rw [lintegral_indicator (isCompact_compactCovering G n).isClosed.measurableSet]
    simp only [he]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hc.continuousOn.integrableOn_compact (isCompact_compactCovering G n))
      (Eventually.of_forall fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (setIntegral_cutoffColumn_le c θ η (isCompact_compactCovering G n))
  · exact fun n => ((continuous_cutoffColumn c θ η).enorm.measurable.pow_const 2).indicator
      (isCompact_compactCovering G n).isClosed.measurableSet
  · exact fun n m h x => indicator_le_indicator_of_subset (compactCovering_subset G h)
      (fun _ => zero_le) x

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem memLp_cutoffColumn (η : K) : MemLp (cutoffColumn c θ η) 2 μ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    (continuous_cutoffColumn c θ η).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact (lintegral_cutoffColumn_le c θ η).trans_lt ENNReal.ofReal_lt_top

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem norm_toLp_cutoffColumn_le (η : K) : ‖(memLp_cutoffColumn c θ η).toLp _‖ ≤ ‖η‖ := by
  rw [Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (continuous_cutoffColumn c θ η).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  refine (ENNReal.rpow_le_rpow (lintegral_cutoffColumn_le c θ η) (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

def cutoffIsometry : K →L[ℂ] Lp K 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun η => (memLp_cutoffColumn c θ η).toLp _
      map_add' := fun η ξ => by
        refine Eq.trans (MemLp.toLp_congr _ ((memLp_cutoffColumn c θ η).add
          (memLp_cutoffColumn c θ ξ)) (Eventually.of_forall fun x => ?_)) (MemLp.toLp_add _ _)
        simp only [cutoffColumn, map_add, smul_add, Pi.add_apply]
      map_smul' := fun a η => by
        refine Eq.trans (MemLp.toLp_congr _ ((memLp_cutoffColumn c θ η).const_smul a)
          (Eventually.of_forall fun x => ?_)) (MemLp.toLp_const_smul _ _)
        simp only [cutoffColumn, map_smul, Pi.smul_apply]
        rw [smul_comm] }
    1 fun η => (norm_toLp_cutoffColumn_le c θ η).trans (one_mul _).ge

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem cutoffIsometry_ae (η : K) :
    (cutoffIsometry c θ η : G → K) =ᵐ[μ] cutoffColumn c θ η :=
  MemLp.coeFn_toLp (memLp_cutoffColumn c θ η)

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem adjoint_cutoffIsometry_apply {f : G → K} (hf : Continuous f) (hs : HasCompactSupport f)
    (F : Lp K 2 μ) (hF : (F : G → K) =ᵐ[μ] f) :
    adjoint (cutoffIsometry c θ) F = ∫ x, cutoffColumn c θ (f x) x ∂μ := by
  have hc : Continuous fun x => cutoffColumn c θ (f x) x :=
    (Complex.continuous_ofReal.comp continuous_modularWeight).smul
      (((representationCLM θ).continuous.comp (continuous_cutoffRootAt c)).clm_apply hf)
  have hi : Integrable (fun x => cutoffColumn c θ (f x) x) μ := by
    refine hc.integrable_of_hasCompactSupport (hs.mono fun x hx h => hx ?_)
    change cutoffColumn c θ (f x) x = 0
    rw [cutoffColumn, h, map_zero, smul_zero]
  refine ext_inner_left ℂ fun η => ?_
  rw [adjoint_inner_right, L2.inner_def, ← integral_inner hi]
  refine integral_congr_ae ?_
  filter_upwards [cutoffIsometry_ae c θ η, hF] with x h₁ h₂
  rw [h₁, h₂, cutoffColumn, cutoffColumn, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_representation_root]

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem adjoint_cutoffIsometry_apply_essential (h : C₀(Y,ℂ)) (hs : HasCompactSupport h) (ζ : K) :
    adjoint (cutoffIsometry c θ) (cutoffIsometry c θ (θ h ζ)) = θ h ζ := by
  let f (x : G) : C₀(Y,ℂ) :=
    (((modularCharacter x : ℝ) : ℂ) • (cutoffRootAt c x * cutoffRootAt c x)) * h
  have hf : Continuous f := ((Complex.continuous_ofReal.comp
    (NNReal.continuous_coe.comp (continuous_modularCharacter μ))).smul
      ((continuous_cutoffRootAt c).mul (continuous_cutoffRootAt c))).mul continuous_const
  have hv (x : G) (y : Y) : f x y =
      (((modularCharacter x : ℝ) * c.function (x • y) : ℝ) : ℂ) * h y := by
    change ((modularCharacter x : ℝ) : ℂ) * (cutoffRootAt c x * cutoffRootAt c x) y * h y = _
    rw [cutoffRootAt_sq_apply, Complex.ofReal_mul]
  have hfs : HasCompactSupport f := by
    let E := {g : G | (g • tsupport h ∩ tsupport c.function).Nonempty}
    have hE : IsCompact E := ProperSMul.isCompact_setOfPred_inter_nonempty hs c.compactSupport
    refine HasCompactSupport.intro hE fun x hx => ?_
    ext y
    rw [hv, ZeroAtInftyContinuousMap.zero_apply]
    by_cases hy : h y = 0
    · rw [hy, mul_zero]
    have hz : c.function (x • y) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hm => hx ?_
      exact ⟨x • y, smul_mem_smul_set (subset_closure hy), hm⟩
    rw [hz, mul_zero, Complex.ofReal_zero, zero_mul]
  have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport hfs
  have hint : ∫ x, f x ∂μ = h := by
    ext y
    let e : C₀(Y,ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
      { toFun := fun g => g y
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 fun g => by
        rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact g.toBCF.norm_coe_le_norm y
    change e (∫ x, f x ∂μ) = h y
    rw [← e.integral_comp_comm hfi]
    change ∫ x, f x y ∂μ = h y
    simp only [hv]
    have hn : ∫ x, (modularCharacter x : ℝ) * c.function (x • y) ∂μ = 1 := by
      have hm : AEStronglyMeasurable (fun x => (modularCharacter x : ℝ) * c.function (x • y)) μ :=
        ((NNReal.continuous_coe.comp (continuous_modularCharacter μ)).mul
          (c.function.continuous.comp (continuous_id.smul continuous_const))).aestronglyMeasurable
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x => mul_nonneg (NNReal.coe_nonneg _) (c.nonneg _)) hm,
        integral_modularCharacter_cutoff c y, ENNReal.toReal_one]
    rw [integral_mul_const, integral_complex_ofReal, hn, Complex.ofReal_one, one_mul]
  refine ext_inner_left ℂ fun η => ?_
  rw [adjoint_inner_right, L2.inner_def]
  let L : C₀(Y,ℂ) →L[ℂ] ℂ := (innerSL ℂ η).comp
    ((ContinuousLinearMap.apply ℂ K ζ).comp (representationCLM θ))
  have he : ∫ x, ⟪cutoffIsometry c θ η x, cutoffIsometry c θ (θ h ζ) x⟫_ℂ ∂μ = ∫ x, L (f x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [cutoffIsometry_ae c θ η, cutoffIsometry_ae c θ (θ h ζ)] with x h₁ h₂
    rw [h₁, h₂, inner_cutoffColumn]
    change _ = ⟪η, θ (f x) ζ⟫_ℂ
    rw [show f x = (((modularCharacter x : ℝ) : ℂ) • (cutoffRootAt c x * cutoffRootAt c x)) * h from
      rfl, map_mul θ, mul_apply_eq_comp]
  rw [he, L.integral_comp_comm hfi, hint]
  rfl

end Operator

end Bost.Criterion.Gamma
