module

public import Bost.Lafforgue.Poincare.EquivariantKernelTranspose
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

theorem integrable_compact_kernel {X Y E F : Type*} [MetricSpace X] [MetricSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {ν : Measure Y} [SFinite ν]
    {K : X × Y → E →L[ℂ] F} (hK : Continuous K) {A : Set X} {B : Set Y} (hA : IsCompact A) (hB : IsCompact B)
    (hK0 : ∀ z, z ∉ A ×ˢ B → K z = 0)
    {f : Y → E} (hf : AEStronglyMeasurable f ν) (hfi : IntegrableOn f B ν) :
    Integrable (fun z : X × Y => K z (f z.2)) (μ.prod ν) := by
  obtain ⟨M,hM⟩ := (hA.prod hB).exists_bound_of_continuousOn hK.continuousOn
  have h1 : Integrable (A.indicator (fun _ => |M|)) μ :=
    (integrable_indicator_iff hA.isClosed.measurableSet).2 (integrableOn_const hA.measure_lt_top.ne)
  have h2 : Integrable (B.indicator (fun y => ‖f y‖)) ν := (integrable_indicator_iff hB.isClosed.measurableSet).2 hfi.norm
  refine (h1.mul_prod h2).mono' ((isBoundedBilinearMap_apply (𝕜 := ℂ) (F := F)).continuous.comp_aestronglyMeasurable
    (hK.aestronglyMeasurable.prodMk hf.comp_snd)) (.of_forall fun z => ?_)
  by_cases hz : z ∈ A ×ˢ B
  · rw [Set.indicator_of_mem hz.1,Set.indicator_of_mem hz.2]
    exact ((K z).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hM z hz).trans (le_abs_self _)) (norm_nonneg _))
  · rw [hK0 z hz,zero_apply,norm_zero]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ => abs_nonneg _) z.1) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) z.2)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem volumeDensity_pos (x : V) : 0 < C.volumeDensity x := zero_lt_one.trans_le (C.frame_det_abs_ge_one x)

theorem integral_volDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V → E) : ∫ x, f x ∂C.vol = ∫ x, C.volumeDensity x • f x ∂volume := by
  let F := fun x => ENNReal.ofReal (C.volumeDensity x)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp C.continuous_absDet.measurable
  change (∫ x, f x ∂(volume : Measure V).withDensity F) = _
  rw [integral_withDensity_eq_integral_toReal_smul hF (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun x => by
    change (ENNReal.ofReal (C.volumeDensity x)).toReal • f x = _
    rw [ENNReal.toReal_ofReal (C.volumeDensity_nonneg x)])

noncomputable def cutConvKernel (m : V → ℝ) (φ : ContDiffBump (0:V)) (z : V × V) : Lam V →L[ℂ] Lam V :=
  ((m z.1 * φ.normed (volume : Measure V) (z.1-z.2) : ℝ) : ℂ) • C.frameTransport z.1 z.2

theorem cutConvKernel_continuous {m : V → ℝ} (hm : Continuous m) (φ : ContDiffBump (0:V)) :
    Continuous (C.cutConvKernel m φ) :=
  (Complex.continuous_ofReal.comp ((hm.comp continuous_fst).mul ((φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous.comp
    (continuous_fst.sub continuous_snd)))).smul C.frameTransport_continuous

theorem cutConvKernel_zero_outside {m : V → ℝ} {R : ℝ} (hR : ∀ x, R < ‖x‖ → m x = 0)
    (φ : ContDiffBump (0:V)) (z : V × V)
    (hz : z ∉ Metric.closedBall (0:V) R ×ˢ Metric.closedBall (0:V) (R+φ.rOut)) :
    C.cutConvKernel m φ z = 0 := by
  by_cases h : ‖z.1‖ ≤ R
  · have h' : R+φ.rOut < ‖z.2‖ := lt_of_not_ge (fun hy => hz ⟨mem_closedBall_zero_iff.2 h,mem_closedBall_zero_iff.2 hy⟩)
    have hd : φ.rOut ≤ ‖z.1-z.2‖ := by
      have he := norm_sub_norm_le z.2 z.1
      rw [norm_sub_rev] at he
      linarith
    have hφ : φ.normed (volume : Measure V) (z.1-z.2) = 0 := by
      by_contra hn
      have hm : z.1-z.2 ∈ Metric.ball (0:V) φ.rOut := by
        rw [← φ.support_normed_eq (μ := (volume : Measure V))]
        exact hn
      exact hd.not_gt (mem_ball_zero_iff.1 hm)
    rw [cutConvKernel,hφ,mul_zero,Complex.ofReal_zero]
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply,zero_apply,zero_smul]
  · rw [cutConvKernel,hR _ (lt_of_not_ge h),zero_mul,Complex.ofReal_zero]
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply,zero_apply,zero_smul]

theorem cutConvRaw_kernel_integral (m : V → ℝ) (φ : ContDiffBump (0:V)) {f : V → Lam V}
    (hf : LocallyIntegrable f C.vol) (x : V) :
    C.cutConvRaw m φ f x = ∫ y, C.cutConvKernel m φ (x,y) (f y) ∂volume := by
  rw [cutConvRaw,C.chartConvRaw_integral φ hf,← integral_smul]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change (m x : ℂ) • (φ.normed (volume : Measure V) (x-y) • C.frameTransport x y (f y)) =
    ((m x * φ.normed (volume : Measure V) (x-y) : ℝ) : ℂ) • C.frameTransport x y (f y)
  rw [← Complex.coe_smul,smul_smul,Complex.ofReal_mul]

theorem cutConvKernel_integrable (m : V → ℝ) (φ : ContDiffBump (0:V)) {f : V → Lam V}
    (hf : LocallyIntegrable f C.vol) (x : V) : Integrable (fun y => C.cutConvKernel m φ (x,y) (f y)) volume := by
  have hb : Integrable (fun y => φ.normed (volume : Measure V) (x-y) • C.frameTransport x y (f y)) volume :=
    ((φ.hasCompactSupport_normed (μ := (volume : Measure V))).convolutionExists_left (lsmul ℝ ℝ)
      (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous (C.locallyIntegrable_frameTransport x hf) x).integrable_swap
  exact (hb.smul (m x : ℂ)).congr (.of_forall fun y => by
    change (m x : ℂ) • (φ.normed (volume : Measure V) (x-y) • C.frameTransport x y (f y)) =
      ((m x * φ.normed (volume : Measure V) (x-y) : ℝ) : ℂ) • C.frameTransport x y (f y)
    rw [← Complex.coe_smul,smul_smul,Complex.ofReal_mul])

noncomputable def cutConvDualRaw (m : V → ℝ) (φ : ContDiffBump (0:V)) (b : V → Lam V) (y : V) : Lam V :=
  (C.volumeDensity y)⁻¹ • ∫ x, C.volumeDensity x • Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x) ∂volume

theorem cutConvDual_integrable {m : V → ℝ} (hm : Continuous m) {R : ℝ} (hm0 : ∀ x, R < ‖x‖ → m x = 0)
    (φ : ContDiffBump (0:V)) {b : V → Lam V} (hb : Continuous b) (y : V) :
    Integrable (fun x => C.volumeDensity x • Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x)) volume := by
  have hcK : Continuous (fun x : V => C.cutConvKernel m φ (x,y)) :=
    (C.cutConvKernel_continuous hm φ).comp (continuous_id.prodMk continuous_const)
  have hcL : Continuous (fun x : V => Lam.bilTranspose (C.cutConvKernel m φ (x,y))) := Lam.bilTransposeCLM.continuous.comp hcK
  apply (C.continuous_absDet.smul (hcL.clm_apply hb)).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_closedBall (0:V) R) fun x hx => ?_
  have hz : R < ‖x‖ := lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.2 h)
  have hK : C.cutConvKernel m φ (x,y) = 0 := by
    rw [cutConvKernel,hm0 x hz,zero_mul,Complex.ofReal_zero]
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply,zero_apply,zero_smul]
  change C.volumeDensity x • Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x) = 0
  have h0 : Lam.bilTranspose (0 : Lam V →L[ℂ] Lam V) (b x) = 0 := Lam.bil_ext (fun z => by
    rw [Lam.bilTranspose_apply,zero_apply]
    simp [Lam.bil])
  rw [hK,h0,smul_zero]

theorem cutConv_pairing_dual {m : V → ℝ} (hm : Continuous m) {R : ℝ} (hm0 : ∀ x, R < ‖x‖ → m x = 0)
    (φ : ContDiffBump (0:V)) {b f : V → Lam V} (hb : Continuous b) (hf : LocallyIntegrable f C.vol) :
    ∫ x, Lam.bil V (b x) (C.cutConvRaw m φ f x) ∂C.vol =
      ∫ y, Lam.bil V (C.cutConvDualRaw m φ b y) (f y) ∂C.vol := by
  let L : V × V → Lam V →L[ℂ] ℂ := fun z => (C.volumeDensity z.1 : ℂ) • (Lam.bilLinear (b z.1)).comp (C.cutConvKernel m φ z)
  have hLb : Continuous (fun z : V × V => Lam.bilLinear (b z.1)) := Lam.bilLinearCLM.continuous.comp (hb.comp continuous_fst)
  have hc : Continuous (fun z : V × V => (Lam.bilLinear (b z.1)).comp (C.cutConvKernel m φ z)) :=
    hLb.clm_comp (C.cutConvKernel_continuous hm φ)
  have hL : Continuous L := (Complex.continuous_ofReal.comp (C.continuous_absDet.comp continuous_fst)).smul hc
  let A := Metric.closedBall (0:V) R
  let B := Metric.closedBall (0:V) (R+φ.rOut)
  have hL0 (z : V × V) (hz : z ∉ A ×ˢ B) : L z = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [L,smul_apply,comp_apply,C.cutConvKernel_zero_outside hm0 φ z hz,zero_apply,map_zero,smul_zero]
  have hf' := hf.mono_measure C.volume_le_vol
  have hF : Integrable (fun z : V × V => L z (f z.2)) ((volume : Measure V).prod volume) :=
    integrable_compact_kernel hL (isCompact_closedBall _ _) (isCompact_closedBall _ _) hL0 hf'.aestronglyMeasurable
      (hf'.integrableOn_isCompact (isCompact_closedBall _ _))
  rw [C.integral_volDensity (fun x => Lam.bil V (b x) (C.cutConvRaw m φ f x)),
    C.integral_volDensity (fun y => Lam.bil V (C.cutConvDualRaw m φ b y) (f y))]
  calc
    _ = (∫ x, ∫ y, L (x,y) (f y) ∂volume ∂volume) := by
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      change C.volumeDensity x • Lam.bil V (b x) (C.cutConvRaw m φ f x) = ∫ y, L (x,y) (f y) ∂volume
      rw [C.cutConvRaw_kernel_integral m φ hf]
      change C.volumeDensity x • Lam.bilLinear (b x) (∫ y, C.cutConvKernel m φ (x,y) (f y) ∂volume) = _
      rw [← (Lam.bilLinear (b x)).integral_comp_comm (C.cutConvKernel_integrable m φ hf x),← integral_smul]
      simp only [L,Complex.coe_smul,smul_apply,comp_apply]
    _ = (∫ y, ∫ x, L (x,y) (f y) ∂volume ∂volume) := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      refine .of_forall fun y => ?_
      change (∫ x, L (x,y) (f y) ∂volume) = C.volumeDensity y • Lam.bil V (C.cutConvDualRaw m φ b y) (f y)
      unfold cutConvDualRaw
      rw [Lam.bil_rsmul_left,← Complex.coe_smul,smul_eq_mul,← mul_assoc,← Complex.ofReal_mul,
        mul_inv_cancel₀ (C.volumeDensity_pos y).ne',Complex.ofReal_one,one_mul,Lam.bil_comm]
      change (∫ x, L (x,y) (f y) ∂volume) =
        Lam.bilLinear (f y) (∫ x, C.volumeDensity x • Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x) ∂volume)
      rw [← (Lam.bilLinear (f y)).integral_comp_comm (C.cutConvDual_integrable hm hm0 φ hb y)]
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      change (C.volumeDensity x : ℂ) • Lam.bil V (b x) (C.cutConvKernel m φ (x,y) (f y)) =
        Lam.bil V (f y) (C.volumeDensity x • Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x))
      rw [Lam.bil_rsmul_right,Lam.bil_comm V (f y),Lam.bilTranspose_apply,smul_eq_mul]

end Chart

end Bost.Lafforgue
