module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public noncomputable section

open MeasureTheory Set Function ContinuousLinearMap
open scoped CompactlySupported ENNReal InnerProductSpace

namespace Bost.Criterion.Haar.Green

variable {X Y Z H : Type*}
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X]
  [LocallyCompactSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
  [LocallyCompactSpace Y]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [T2Space Z]
  [LocallyCompactSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [SFinite μ]
  (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] [SFinite ν]
  (ρ : Measure Z) [IsFiniteMeasureOnCompacts ρ] [SFinite ρ]

def leftSupport (κ : C_c(X × Y, H →L[ℂ] H)) : Set X := Prod.fst '' tsupport κ

def rightSupport (κ : C_c(X × Y, H →L[ℂ] H)) : Set Y := Prod.snd '' tsupport κ

omit [LocallyCompactSpace X] [LocallyCompactSpace Y] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y] [CompleteSpace H] in
theorem isCompact_leftSupport (κ : C_c(X × Y, H →L[ℂ] H)) : IsCompact (leftSupport κ) :=
  κ.hasCompactSupport.image continuous_fst

omit [LocallyCompactSpace X] [LocallyCompactSpace Y] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y] [CompleteSpace H] in
theorem isCompact_rightSupport (κ : C_c(X × Y, H →L[ℂ] H)) : IsCompact (rightSupport κ) :=
  κ.hasCompactSupport.image continuous_snd

omit [LocallyCompactSpace X] [LocallyCompactSpace Y] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y] [CompleteSpace H] in
theorem kernel_eq_zero_left (κ : C_c(X × Y, H →L[ℂ] H)) {x : X} (hx : x ∉ leftSupport κ) (y : Y) :
    κ (x, y) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, rfl⟩

omit [LocallyCompactSpace X] [LocallyCompactSpace Y] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y] [CompleteSpace H] in
theorem kernel_eq_zero_right (κ : C_c(X × Y, H →L[ℂ] H)) (x : X) {y : Y} (hy : y ∉ rightSupport κ) :
    κ (x, y) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, rfl⟩

omit [LocallyCompactSpace X] [LocallyCompactSpace Y] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y] [CompleteSpace H] in
theorem exists_kernel_bound (κ : C_c(X × Y, H →L[ℂ] H)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖κ p‖ ≤ C := by
  obtain ⟨C, hC⟩ := κ.hasCompactSupport.exists_bound_of_continuous κ.continuous
  exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩

variable {μ ν ρ}

omit [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X] [CompleteSpace H]
  [SFinite ν] in
theorem integrable_kernel (κ : C_c(X × Y, H →L[ℂ] H)) (h : Lp H 2 ν) (x : X) :
    Integrable (fun y => κ (x, y) (h y)) ν := by
  obtain ⟨C, hC, hb⟩ := exists_kernel_bound κ
  have hk : Continuous fun y => κ (x, y) := κ.continuous.comp (Continuous.prodMk_right x)
  have hi : IntegrableOn (fun y => ‖h y‖) (rightSupport κ) ν :=
    (((Lp.memLp h).locallyIntegrable one_le_two).integrableOn_isCompact
      (isCompact_rightSupport κ)).norm
  have hm : AEStronglyMeasurable (fun y => κ (x, y) (h y)) ν :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hk.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable h))
  refine ((hi.integrable_indicator (isCompact_rightSupport κ).measurableSet).const_mul C).mono' hm
    (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ rightSupport κ
  · rw [indicator_of_mem hy]
    exact (κ (x, y)).le_of_opNorm_le (hb _) _
  · rw [kernel_eq_zero_right κ x hy, indicator_of_notMem hy, zero_apply, norm_zero,
      mul_zero]

omit [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompleteSpace H] [SFinite ν] in
theorem continuous_kernelValue (κ : C_c(X × Y, H →L[ℂ] H)) (h : Lp H 2 ν) :
    Continuous fun x => ∫ y, κ (x, y) (h y) ∂ν := by
  obtain ⟨C, hC, hb⟩ := exists_kernel_bound κ
  have hi : IntegrableOn (fun y => ‖h y‖) (rightSupport κ) ν :=
    (((Lp.memLp h).locallyIntegrable one_le_two).integrableOn_isCompact
      (isCompact_rightSupport κ)).norm
  refine continuous_of_dominated (bound := fun y => C * (rightSupport κ).indicator (fun y => ‖h y‖) y)
    (fun x => (integrable_kernel κ h x).aestronglyMeasurable) (fun x => ae_of_all _ fun y => ?_)
    ((hi.integrable_indicator (isCompact_rightSupport κ).measurableSet).const_mul C)
    (ae_of_all _ fun y => ?_)
  · by_cases hy : y ∈ rightSupport κ
    · rw [indicator_of_mem hy]
      exact (κ (x, y)).le_of_opNorm_le (hb _) _
    · rw [kernel_eq_zero_right κ x hy, indicator_of_notMem hy, zero_apply, norm_zero,
        mul_zero]
  · exact (κ.continuous.comp (Continuous.prodMk_left y)).clm_apply continuous_const

omit [LocallyCompactSpace X] [LocallyCompactSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y] [IsFiniteMeasureOnCompacts ν] [BorelSpace X] [SFinite μ] [CompleteSpace H] [SFinite ν] [MeasurableSpace X]
  [SecondCountableTopology X] [T2Space X] in
theorem hasCompactSupport_kernelValue (κ : C_c(X × Y, H →L[ℂ] H)) (h : Y → H) [T2Space X] :
    HasCompactSupport fun x => ∫ y, κ (x, y) (h y) ∂ν := by
  refine HasCompactSupport.intro (isCompact_leftSupport κ) fun x hx => ?_
  simp only [kernel_eq_zero_left κ hx, zero_apply, integral_zero]

omit [LocallyCompactSpace X] [SFinite μ] [CompleteSpace H] [SFinite ν] in
theorem memLp_kernelValue (κ : C_c(X × Y, H →L[ℂ] H)) (h : Lp H 2 ν) :
    MemLp (fun x => ∫ y, κ (x, y) (h y) ∂ν) 2 μ :=
  (continuous_kernelValue κ h).memLp_of_hasCompactSupport (hasCompactSupport_kernelValue κ h)

omit [LocallyCompactSpace X] [SecondCountableTopology Y] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X] [CompleteSpace H]
  [SFinite ν] in
theorem exists_kernelValue_bound (κ : C_c(X × Y, H →L[ℂ] H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Lp H 2 ν) (x : X),
      ‖∫ y, κ (x, y) (h y) ∂ν‖ ≤ C * ‖h‖ := by
  obtain ⟨C, hC, hb⟩ := exists_kernel_bound κ
  have hs := (isCompact_rightSupport κ).measurableSet
  have hf : ν (rightSupport κ) ≠ ∞ := (isCompact_rightSupport κ).measure_lt_top.ne
  refine ⟨C * ‖indicatorConstLp 2 hs hf (1 : ℝ)‖, mul_nonneg hC (norm_nonneg _), fun h x => ?_⟩
  have hn : ∫ y in rightSupport κ, ‖h y‖ ∂ν ≤ ‖indicatorConstLp 2 hs hf (1 : ℝ)‖ * ‖h‖ := by
    have hm := (Lp.memLp h).norm
    have he : ⟪indicatorConstLp 2 hs hf (1 : ℝ), hm.toLp _⟫_ℝ = ∫ y in rightSupport κ, ‖h y‖ ∂ν := by
      rw [L2.inner_indicatorConstLp_one]
      exact integral_congr_ae (ae_restrict_of_ae hm.coeFn_toLp)
    have hl : ‖hm.toLp (fun y => ‖h y‖)‖ = ‖h‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm (⇑h) (Lp.aestronglyMeasurable h)]
      rfl
    rw [← he, ← hl]
    exact real_inner_le_norm _ _
  have hi : IntegrableOn (fun y => ‖h y‖) (rightSupport κ) ν :=
    (((Lp.memLp h).locallyIntegrable one_le_two).integrableOn_isCompact
      (isCompact_rightSupport κ)).norm
  calc
    _ ≤ ∫ y, C * (rightSupport κ).indicator (fun y => ‖h y‖) y ∂ν := by
      refine norm_integral_le_of_norm_le ((hi.integrable_indicator hs).const_mul C)
        (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ rightSupport κ
      · rw [indicator_of_mem hy]
        exact (κ (x, y)).le_of_opNorm_le (hb _) _
      · rw [kernel_eq_zero_right κ x hy, indicator_of_notMem hy, zero_apply, norm_zero,
          mul_zero]
    _ = C * ∫ y in rightSupport κ, ‖h y‖ ∂ν := by rw [integral_const_mul, integral_indicator hs]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hn hC

variable (μ ν)

def kernelLinear (κ : C_c(X × Y, H →L[ℂ] H)) : Lp H 2 ν →ₗ[ℂ] Lp H 2 μ where
  toFun h := (memLp_kernelValue (μ := μ) κ h).toLp _
  map_add' a b := by
    rw [← MemLp.toLp_add (memLp_kernelValue κ a) (memLp_kernelValue κ b)]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
    rw [Pi.add_apply, ← integral_add (integrable_kernel κ a x) (integrable_kernel κ b x)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add a b] with y hy
    rw [hy, Pi.add_apply, map_add]
  map_smul' c a := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_kernelValue κ a)]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
    rw [Pi.smul_apply, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c a] with y hy
    rw [hy, Pi.smul_apply, map_smul]

omit [LocallyCompactSpace X] [CompleteSpace H] [SFinite μ] [SFinite ν] in
theorem exists_kernelLinear_bound (κ : C_c(X × Y, H →L[ℂ] H)) :
    ∃ C : ℝ, ∀ h : Lp H 2 ν, ‖kernelLinear μ ν κ h‖ ≤ C * ‖h‖ := by
  obtain ⟨C, hC, hb⟩ := exists_kernelValue_bound (ν := ν) κ
  have hs := (isCompact_leftSupport κ).measurableSet
  have hf : μ (leftSupport κ) ≠ ∞ := (isCompact_leftSupport κ).measure_lt_top.ne
  refine ⟨C * ‖indicatorConstLp 2 hs hf (1 : ℝ)‖, fun h => ?_⟩
  have hle : ‖kernelLinear μ ν κ h‖ ≤ (C * ‖h‖) * ‖indicatorConstLp 2 hs hf (1 : ℝ)‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_kernelValue (μ := μ) κ h).coeFn_toLp,
      indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hf) (c := (1 : ℝ))] with x hx hi
    change ‖((memLp_kernelValue (μ := μ) κ h).toLp _ : X → H) x‖ ≤ _
    rw [hx, hi]
    by_cases hm : x ∈ leftSupport κ
    · rw [indicator_of_mem hm, norm_one, mul_one]
      exact hb h x
    · simp only [kernel_eq_zero_left κ hm, zero_apply, integral_zero, norm_zero,
        indicator_of_notMem hm, mul_zero, le_refl]
  exact hle.trans_eq (by ring)

def kernelCLM (κ : C_c(X × Y, H →L[ℂ] H)) : Lp H 2 ν →L[ℂ] Lp H 2 μ :=
  (kernelLinear μ ν κ).mkContinuousOfExistsBound (exists_kernelLinear_bound μ ν κ)

omit [LocallyCompactSpace X] [CompleteSpace H] [SFinite μ] [SFinite ν] in
theorem kernelCLM_ae (κ : C_c(X × Y, H →L[ℂ] H)) (h : Lp H 2 ν) :
    (kernelCLM μ ν κ h : X → H) =ᵐ[μ] fun x => ∫ y, κ (x, y) (h y) ∂ν :=
  (memLp_kernelValue κ h).coeFn_toLp

omit [CompleteSpace H] [SFinite μ] [SFinite ν] in
theorem integrable_kernelPairing (κ : C_c(X × Y, H →L[ℂ] H)) (v : Lp H 2 μ) (h : Lp H 2 ν) :
    Integrable (fun p : X × Y => ⟪v p.1, κ p (h p.2)⟫_ℂ) (μ.prod ν) := by
  obtain ⟨C, hC, hb⟩ := exists_kernel_bound κ
  have hvi : IntegrableOn (fun x => ‖v x‖) (leftSupport κ) μ :=
    (((Lp.memLp v).locallyIntegrable one_le_two).integrableOn_isCompact
      (isCompact_leftSupport κ)).norm
  have hhi : IntegrableOn (fun y => ‖h y‖) (rightSupport κ) ν :=
    (((Lp.memLp h).locallyIntegrable one_le_two).integrableOn_isCompact
      (isCompact_rightSupport κ)).norm
  have hi := hvi.integrable_indicator (isCompact_leftSupport κ).measurableSet
  have hj := hhi.integrable_indicator (isCompact_rightSupport κ).measurableSet
  have hm : AEStronglyMeasurable (fun p : X × Y => ⟪v p.1, κ p (h p.2)⟫_ℂ) (μ.prod ν) :=
    (Lp.aestronglyMeasurable v).comp_fst.inner
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (κ.continuous.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable h).comp_snd))
  refine ((hi.mul_prod hj).const_mul C).mono' hm (ae_of_all _ fun p => ?_)
  by_cases h₁ : p.1 ∈ leftSupport κ
  · by_cases h₂ : p.2 ∈ rightSupport κ
    · rw [indicator_of_mem h₁, indicator_of_mem h₂]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((κ p).le_of_opNorm_le (hb _) _) (norm_nonneg _)
    · rw [kernel_eq_zero_right κ p.1 h₂, zero_apply, inner_zero_right, norm_zero,
        indicator_of_notMem h₂, mul_zero, mul_zero]
  · rw [kernel_eq_zero_left κ h₁, zero_apply, inner_zero_right, norm_zero,
      indicator_of_notMem h₁, zero_mul, mul_zero]

omit [LocallyCompactSpace X] [SFinite μ] [SFinite ν] in
theorem inner_kernelCLM (κ : C_c(X × Y, H →L[ℂ] H)) (v : Lp H 2 μ) (h : Lp H 2 ν) :
    ⟪v, kernelCLM μ ν κ h⟫_ℂ = ∫ x, ∫ y, ⟪v x, κ (x, y) (h y)⟫_ℂ ∂ν ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [kernelCLM_ae μ ν κ h] with x hx
  rw [hx, integral_inner (integrable_kernel κ h x)]

def kernelAdjoint (κ : C_c(X × Y, H →L[ℂ] H)) : C_c(Y × X, H →L[ℂ] H) where
  toFun p := star (κ (p.2, p.1))
  continuous_toFun := continuous_star.comp (κ.continuous.comp continuous_swap)
  hasCompactSupport' := by
    refine HasCompactSupport.intro
      ((isCompact_rightSupport κ).prod (isCompact_leftSupport κ)) fun p hp => ?_
    by_cases h₁ : p.1 ∈ rightSupport κ
    · have h₂ : p.2 ∉ leftSupport κ := fun h => hp ⟨h₁, h⟩
      rw [kernel_eq_zero_left κ h₂, star_zero]
    · rw [kernel_eq_zero_right κ _ h₁, star_zero]

omit [LocallyCompactSpace X] [LocallyCompactSpace Y] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
@[simp] theorem kernelAdjoint_apply (κ : C_c(X × Y, H →L[ℂ] H)) (p : Y × X) :
    kernelAdjoint κ p = star (κ (p.2, p.1)) := rfl

theorem adjoint_kernelCLM (κ : C_c(X × Y, H →L[ℂ] H)) :
    adjoint (kernelCLM μ ν κ) = kernelCLM ν μ (kernelAdjoint κ) := by
  symm
  refine (eq_adjoint_iff _ _).mpr fun v h => ?_
  rw [← inner_conj_symm, inner_kernelCLM]
  have he : ∀ (y : Y) (x : X), starRingEnd ℂ ⟪h y, kernelAdjoint κ (y, x) (v x)⟫_ℂ =
      ⟪v x, κ (x, y) (h y)⟫_ℂ := by
    intro y x
    rw [inner_conj_symm, kernelAdjoint_apply, star_eq_adjoint, adjoint_inner_left]
  have hs : starRingEnd ℂ (∫ y, ∫ x, ⟪h y, kernelAdjoint κ (y, x) (v x)⟫_ℂ ∂μ ∂ν) =
      ∫ y, ∫ x, ⟪v x, κ (x, y) (h y)⟫_ℂ ∂μ ∂ν := by
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change starRingEnd ℂ (∫ x, _ ∂μ) = _
    rw [← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun x => he y x)
  rw [hs, inner_kernelCLM]
  exact (integral_integral_swap (integrable_kernelPairing μ ν κ v h)).symm

variable {μ ν}

def compositeValue (κ₁ : C_c(X × Y, H →L[ℂ] H)) (κ₂ : C_c(Y × Z, H →L[ℂ] H)) (ν : Measure Y)
    (p : X × Z) : H →L[ℂ] H :=
  ∫ y, (κ₁ (p.1, y)).comp (κ₂ (y, p.2)) ∂ν

omit [T2Space X] [T2Space Y] [T2Space Z] [CompleteSpace H] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] [SFinite ν] in
theorem continuous_compositeValue (κ₁ : C_c(X × Y, H →L[ℂ] H)) (κ₂ : C_c(Y × Z, H →L[ℂ] H)) :
    Continuous (compositeValue κ₁ κ₂ ν) := by
  have he : compositeValue κ₁ κ₂ ν = fun p : X × Z =>
      ∫ y in rightSupport κ₁, (κ₁ (p.1, y)).comp (κ₂ (y, p.2)) ∂ν := by
    funext p
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [kernel_eq_zero_right κ₁ p.1 hy, zero_comp]
  rw [he]
  refine continuous_parametric_integral_of_continuous ?_ (isCompact_rightSupport κ₁)
  exact (κ₁.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).clm_comp
    (κ₂.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))

def kernelComp (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] (κ₁ : C_c(X × Y, H →L[ℂ] H))
    (κ₂ : C_c(Y × Z, H →L[ℂ] H)) : C_c(X × Z, H →L[ℂ] H) where
  toFun := compositeValue κ₁ κ₂ ν
  continuous_toFun := continuous_compositeValue κ₁ κ₂
  hasCompactSupport' := by
    refine HasCompactSupport.intro
      ((isCompact_leftSupport κ₁).prod (isCompact_rightSupport κ₂)) fun p hp => ?_
    have h : ∀ y, (κ₁ (p.1, y)).comp (κ₂ (y, p.2)) = 0 := by
      intro y
      by_cases h₁ : p.1 ∈ leftSupport κ₁
      · rw [kernel_eq_zero_right κ₂ y (fun h => hp ⟨h₁, h⟩), comp_zero]
      · rw [kernel_eq_zero_left κ₁ h₁, zero_comp]
    simp only [compositeValue, h, integral_zero]

omit [MeasurableSpace X] [BorelSpace X] [T2Space Y] [MeasurableSpace Z] [BorelSpace Z] [CompleteSpace H] [SFinite ν] in
@[simp] theorem kernelComp_apply (κ₁ : C_c(X × Y, H →L[ℂ] H)) (κ₂ : C_c(Y × Z, H →L[ℂ] H))
    (p : X × Z) : kernelComp ν κ₁ κ₂ p = ∫ y, (κ₁ (p.1, y)).comp (κ₂ (y, p.2)) ∂ν := rfl

omit [LocallyCompactSpace X] [LocallyCompactSpace Y] [CompleteSpace H] [SFinite ν] [SFinite ρ] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X] in
theorem integrable_composite (κ₁ : C_c(X × Y, H →L[ℂ] H)) (κ₂ : C_c(Y × Z, H →L[ℂ] H))
    (h : Lp H 2 ρ) (x : X) :
    Integrable (fun p : Y × Z => κ₁ (x, p.1) (κ₂ p (h p.2))) (ν.prod ρ) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_kernel_bound κ₁
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_kernel_bound κ₂
  have hi : Integrable ((rightSupport κ₁).indicator fun _ => (1 : ℝ)) ν :=
    (integrableOn_const (isCompact_rightSupport κ₁).measure_lt_top.ne).integrable_indicator
      (isCompact_rightSupport κ₁).measurableSet
  have hhi : IntegrableOn (fun z => ‖h z‖) (rightSupport κ₂) ρ :=
    (((Lp.memLp h).locallyIntegrable one_le_two).integrableOn_isCompact
      (isCompact_rightSupport κ₂)).norm
  have hj := hhi.integrable_indicator (isCompact_rightSupport κ₂).measurableSet
  have hk : Continuous fun p : Y × Z => κ₁ (x, p.1) :=
    κ₁.continuous.comp (continuous_const.prodMk continuous_fst)
  have hm : AEStronglyMeasurable (fun p : Y × Z => κ₁ (x, p.1) (κ₂ p (h p.2))) (ν.prod ρ) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hk.aestronglyMeasurable.prodMk
        ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
          (κ₂.continuous.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable h).comp_snd)))
  refine ((hi.mul_prod hj).const_mul (C₁ * C₂)).mono' hm (ae_of_all _ fun p => ?_)
  by_cases h₁ : p.1 ∈ rightSupport κ₁
  · by_cases h₂ : p.2 ∈ rightSupport κ₂
    · rw [indicator_of_mem h₁, indicator_of_mem h₂, one_mul, mul_assoc]
      exact (κ₁ (x, p.1)).le_of_opNorm_le_of_le (hb₁ _) ((κ₂ p).le_of_opNorm_le (hb₂ _) _)
    · rw [kernel_eq_zero_right κ₂ p.1 h₂, zero_apply, map_zero, norm_zero,
        indicator_of_notMem h₂, mul_zero, mul_zero]
  · rw [kernel_eq_zero_right κ₁ x h₁, zero_apply, norm_zero,
      indicator_of_notMem h₁, zero_mul, mul_zero]

omit [SFinite μ] in
theorem kernelCLM_comp (κ₁ : C_c(X × Y, H →L[ℂ] H)) (κ₂ : C_c(Y × Z, H →L[ℂ] H)) :
    (kernelCLM μ ν κ₁).comp (kernelCLM ν ρ κ₂) = kernelCLM μ ρ (kernelComp ν κ₁ κ₂) := by
  refine ContinuousLinearMap.ext fun h => Lp.ext ?_
  filter_upwards [kernelCLM_ae μ ν κ₁ (kernelCLM ν ρ κ₂ h),
    kernelCLM_ae μ ρ (kernelComp ν κ₁ κ₂) h] with x h₁ h₂
  change (kernelCLM μ ν κ₁ (kernelCLM ν ρ κ₂ h) : X → H) x = _
  rw [h₁, h₂]
  calc
    _ = ∫ y, ∫ z, κ₁ (x, y) (κ₂ (y, z) (h z)) ∂ρ ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [kernelCLM_ae ν ρ κ₂ h] with y hy
      rw [hy]
      exact ((κ₁ (x, y)).integral_comp_comm (integrable_kernel κ₂ h y)).symm
    _ = ∫ z, ∫ y, κ₁ (x, y) (κ₂ (y, z) (h z)) ∂ν ∂ρ :=
      integral_integral_swap (integrable_composite κ₁ κ₂ h x)
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have hc : Continuous fun y => (κ₁ (x, y)).comp (κ₂ (y, z)) :=
        (κ₁.continuous.comp (Continuous.prodMk_right x)).clm_comp
          (κ₂.continuous.comp (Continuous.prodMk_left z))
      have hs : HasCompactSupport fun y => (κ₁ (x, y)).comp (κ₂ (y, z)) := by
        refine HasCompactSupport.intro (isCompact_rightSupport κ₁) fun y hy => ?_
        rw [kernel_eq_zero_right κ₁ x hy, zero_comp]
      exact (integral_apply (hc.integrable_of_hasCompactSupport hs) (h z)).symm

end Bost.Criterion.Haar.Green
