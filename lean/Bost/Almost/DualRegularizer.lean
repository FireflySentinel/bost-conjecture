module

public import Bost.Lafforgue.Poincare.EquivariantDualConv

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

theorem integrable_compact_bilinearKernel {X Y E F H : Type*} [MetricSpace X] [MetricSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [ProperSpace F]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {μ : Measure X} [SFinite μ] {ν : Measure Y} [SFinite ν]
    {K : X × Y → E →L[ℂ] F →L[ℂ] H} (hK : Continuous K) {A : Set X} {B : Set Y} (hA : IsCompact A) (hB : IsCompact B)
    (hK0 : ∀ z, z ∉ A ×ˢ B → K z = 0)
    {b : X → E} {f : Y → F} (hb : AEStronglyMeasurable b μ) (hf : AEStronglyMeasurable f ν)
    (hbi : IntegrableOn b A μ) (hfi : IntegrableOn f B ν) :
    Integrable (fun z : X × Y => K z (b z.1) (f z.2)) (μ.prod ν) := by
  have hc : Continuous fun q : (X × Y) × E × F => K q.1 q.2.1 q.2.2 :=
    ((hK.comp continuous_fst).clm_apply (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)
  obtain ⟨M,hM'⟩ := ((hA.prod hB).prod ((isCompact_closedBall (0:E) 1).prod (isCompact_closedBall (0:F) 1))).exists_bound_of_continuousOn hc.continuousOn
  have hM (z : X × Y) (hz : z ∈ A ×ˢ B) : ‖K z‖ ≤ |M| := by
    apply opNorm_le_of_unit_norm (abs_nonneg M)
    intro e he
    apply opNorm_le_of_unit_norm (abs_nonneg M)
    intro f hf
    exact (hM' (z,e,f) ⟨hz,mem_closedBall_zero_iff.2 he.le,mem_closedBall_zero_iff.2 hf.le⟩).trans (le_abs_self _)
  have h1 : Integrable (A.indicator (fun x => |M| * ‖b x‖)) μ :=
    (integrable_indicator_iff hA.isClosed.measurableSet).2 (hbi.norm.const_mul _)
  have h2 : Integrable (B.indicator (fun y => ‖f y‖)) ν :=
    (integrable_indicator_iff hB.isClosed.measurableSet).2 hfi.norm
  have hKb : AEStronglyMeasurable (fun z : X × Y => K z (b z.1)) (μ.prod ν) :=
    ((hK.comp continuous_fst).clm_apply continuous_snd).comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk hb.comp_fst)
  refine (h1.mul_prod h2).mono' ((isBoundedBilinearMap_apply (𝕜 := ℂ) (F := H)).continuous.comp_aestronglyMeasurable
    (hKb.prodMk hf.comp_snd)) (.of_forall fun z => ?_)
  by_cases hz : z ∈ A ×ˢ B
  · rw [Set.indicator_of_mem hz.1,Set.indicator_of_mem hz.2]
    exact ((K z (b z.1)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (((K z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _))) (norm_nonneg _))
  · rw [hK0 z hz,zero_apply,zero_apply,norm_zero]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)) z.1)
      (Set.indicator_nonneg (fun _ _ => norm_nonneg _) z.2)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem dualConvInput_locallyIntegrable {m : V → ℝ} (hm : Continuous m) {b : V → Lam V} (hb : LocallyIntegrable b volume) :
    LocallyIntegrable (C.dualConvInput m b) volume := by
  let T (x : V) := ((C.volumeDensity x*m x:ℝ):ℂ) • Lam.bilTranspose (C.frameTransport x 0)
  have hT : Continuous T := (Complex.continuous_ofReal.comp (C.continuous_absDet.mul hm)).smul
    (Lam.bilTransposeCLM.continuous.comp (C.frameTransport_continuous.comp (continuous_id.prodMk continuous_const)))
  let : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  let : ProperSpace (Lam V) := FiniteDimensional.proper ℂ _
  exact (locallyIntegrable_apply_field hT hb).congr (ae_of_all _ fun x => by change (((C.volumeDensity x*m x:ℝ):ℂ) • Lam.bilTranspose (C.frameTransport x 0)) (b x) = _; rw [smul_apply,Complex.coe_smul]; rfl)

theorem cutConvDualRaw_eq_conv_locallyIntegrable {m : V → ℝ} (hm : Continuous m) (φ : ContDiffBump (0:V))
    {b : V → Lam V} (hb : LocallyIntegrable b volume) (y : V) :
    C.cutConvDualRaw m φ b y = (C.volumeDensity y)⁻¹ • Lam.bilTranspose (C.frameTransport 0 y)
        ((φ.normed (volume : Measure V) ⋆[lsmul ℝ ℝ,volume] C.dualConvInput m b) y) := by
  let L := Lam.bilTranspose (C.frameTransport 0 y)
  let u := C.dualConvInput m b
  let a := φ.normed (volume : Measure V)
  have hi : ConvolutionExistsAt a u y (lsmul ℝ ℝ) volume :=
    (φ.hasCompactSupport_normed (μ := (volume : Measure V))).convolutionExists_left (lsmul ℝ ℝ)
      (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous (C.dualConvInput_locallyIntegrable hm hb) y
  have hswap : (a ⋆[lsmul ℝ ℝ,volume] u) y = ∫ x, a (y-x) • u x ∂volume := convolution_lsmul_swap
  unfold cutConvDualRaw
  rw [hswap]
  change (C.volumeDensity y)⁻¹ • (∫ x, C.volumeDensity x • Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x) ∂volume) = _ • L (∫ x, a (y-x) • u x ∂volume)
  have hi' : Integrable (fun x => a (y-x) • u x) (volume : Measure V) := hi.integrable_swap
  rw [← L.integral_comp_comm hi']
  congr 1
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  have hφ : a (x-y) = a (y-x) := by rw [← neg_sub]; exact φ.normed_neg _
  have hF : C.frameTransport x y = (C.frameTransport x 0).comp (C.frameTransport 0 y) := (C.frameTransport_comp x 0 y).symm
  change C.volumeDensity x • Lam.bilTranspose (((m x*a (x-y):ℝ):ℂ) • C.frameTransport x y) (b x) =
    L (a (y-x) • ((C.volumeDensity x*m x) • Lam.bilTranspose (C.frameTransport x 0) (b x)))
  have hT (c : ℂ) (T : Lam V →L[ℂ] Lam V) : Lam.bilTranspose (c • T) = c • Lam.bilTranspose T := Lam.bilTransposeCLM.map_smul c T
  rw [hφ,hT,hF,Lam.bilTranspose_comp,smul_apply,← Complex.coe_smul,map_smul_of_tower,map_smul_of_tower]
  change C.volumeDensity x • ((m x * a (y-x)) • L (Lam.bilTranspose (C.frameTransport x 0) (b x))) =
    a (y-x) • ((C.volumeDensity x*m x) • L (Lam.bilTranspose (C.frameTransport x 0) (b x)))
  simp only [smul_smul]
  congr 1
  ring

theorem cutConvDualRaw_smooth_locallyIntegrable {m : V → ℝ} (hm : Continuous m) (φ : ContDiffBump (0:V))
    {b : V → Lam V} (hb : LocallyIntegrable b volume) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.cutConvDualRaw m φ b) := by
  have h : C.cutConvDualRaw m φ b = fun y => (C.volumeDensity y)⁻¹ • Lam.bilTranspose (C.frameTransport 0 y)
        ((φ.normed (volume : Measure V) ⋆[lsmul ℝ ℝ,volume] C.dualConvInput m b) y) :=
    funext (C.cutConvDualRaw_eq_conv_locallyIntegrable hm φ hb)
  rw [h]
  exact smooth_dualConv_aux Lam.bilTransposeCLM
    (C.frameTransport_smooth.comp (contDiff_const.prodMk contDiff_id)) C.volumeDensity_smooth
    (fun y => (C.volumeDensity_pos y).ne') φ (C.dualConvInput_locallyIntegrable hm hb)

theorem cutConvDual_integrable_locallyIntegrable {m : V → ℝ} (hm : Continuous m) {R : ℝ} (hm0 : ∀ x, R < ‖x‖ → m x = 0)
    (φ : ContDiffBump (0:V)) {b : V → Lam V} (hb : LocallyIntegrable b volume) (y : V) :
    Integrable (fun x => C.volumeDensity x • Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x)) volume := by
  let T (x : V) := (C.volumeDensity x : ℂ) • Lam.bilTranspose (C.cutConvKernel m φ (x,y))
  have hT : Continuous T := (Complex.continuous_ofReal.comp C.continuous_absDet).smul
    (Lam.bilTransposeCLM.continuous.comp ((C.cutConvKernel_continuous hm φ).comp (continuous_id.prodMk continuous_const)))
  let : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  let : ProperSpace (Lam V) := FiniteDimensional.proper ℂ _
  have hl : LocallyIntegrable (fun x => T x (b x)) volume := locallyIntegrable_apply_field hT hb
  have hi := hl.integrableOn_isCompact (isCompact_closedBall (0:V) R)
  have hmz : ∀ x ∉ Metric.closedBall (0:V) R, T x (b x) = 0 := by
    intro x hx
    have hK := C.cutConvKernel_zero_outside hm0 φ (x,y) (fun hz => hx hz.1)
    change (C.volumeDensity x : ℂ) • Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x) = 0
    have h0 : Lam.bilTranspose (0 : Lam V →L[ℂ] Lam V) = 0 := Lam.bilTransposeCLM.map_zero
    rw [hK,h0,zero_apply,smul_zero]
  have he : (fun x => T x (b x)) = (Metric.closedBall (0:V) R).indicator (fun x => T x (b x)) := by
    funext x
    by_cases hx : x ∈ Metric.closedBall (0:V) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,hmz x hx]
  have hI : Integrable (fun x => T x (b x)) volume := he ▸ (integrable_indicator_iff measurableSet_closedBall).2 hi
  exact hI.congr (ae_of_all _ fun x => by change (C.volumeDensity x : ℂ) • Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x) = _; rw [Complex.coe_smul])

theorem cutConv_pairing_dual_locallyIntegrable {m : V → ℝ} (hm : Continuous m) {R : ℝ} (hm0 : ∀ x, R < ‖x‖ → m x = 0)
    (φ : ContDiffBump (0:V)) {b f : V → Lam V} (hb : LocallyIntegrable b C.vol) (hf : LocallyIntegrable f C.vol) :
    ∫ x, Lam.bil V (b x) (C.cutConvRaw m φ f x) ∂C.vol =
      ∫ y, Lam.bil V (C.cutConvDualRaw m φ b y) (f y) ∂C.vol := by
  let T (z : V × V) : Lam V →L[ℂ] Lam V := Lam.bilTranspose (C.cutConvKernel m φ z)
  let D : Lam V →L[ℂ] (Lam V →L[ℂ] ℂ) := Lam.bilLinearCLM
  let L : V × V → Lam V →L[ℂ] Lam V →L[ℂ] ℂ := fun z => (C.volumeDensity z.1 : ℂ) • (D.comp (T z))
  have h1 : Continuous T := Lam.bilTransposeCLM.continuous.comp (C.cutConvKernel_continuous hm φ)
  have h2 : Continuous fun z => D.comp (T z) := h1.const_clm_comp D
  have hL : Continuous L := (Complex.continuous_ofReal.comp (C.continuous_absDet.comp continuous_fst)).smul h2
  let A := Metric.closedBall (0:V) R
  let B := Metric.closedBall (0:V) (R+φ.rOut)
  have hL0 (z : V × V) (hz : z ∉ A ×ˢ B) : L z = 0 := by
    apply ContinuousLinearMap.ext
    intro b
    apply ContinuousLinearMap.ext
    intro f
    have h0 : Lam.bilTranspose (0 : Lam V →L[ℂ] Lam V) = 0 := Lam.bilTransposeCLM.map_zero
    simp only [L,T,D,smul_apply,comp_apply,C.cutConvKernel_zero_outside hm0 φ z hz,h0,zero_apply,map_zero,smul_zero]
  have hf' := hf.mono_measure C.volume_le_vol
  have hb' := hb.mono_measure C.volume_le_vol
  let : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  let : ProperSpace (Lam V) := FiniteDimensional.proper ℂ _
  have hF : Integrable (fun z : V × V => L z (b z.1) (f z.2)) ((volume : Measure V).prod volume) :=
    integrable_compact_bilinearKernel hL (isCompact_closedBall _ _) (isCompact_closedBall _ _) hL0 hb'.aestronglyMeasurable hf'.aestronglyMeasurable
      (hb'.integrableOn_isCompact (isCompact_closedBall _ _)) (hf'.integrableOn_isCompact (isCompact_closedBall _ _))
  rw [C.integral_volDensity (fun x => Lam.bil V (b x) (C.cutConvRaw m φ f x)),
    C.integral_volDensity (fun y => Lam.bil V (C.cutConvDualRaw m φ b y) (f y))]
  calc
    _ = (∫ x, ∫ y, L (x,y) (b x) (f y) ∂volume ∂volume) := by
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      change C.volumeDensity x • Lam.bil V (b x) (C.cutConvRaw m φ f x) = ∫ y, L (x,y) (b x) (f y) ∂volume
      rw [C.cutConvRaw_kernel_integral m φ hf]
      change C.volumeDensity x • Lam.bilLinear (b x) (∫ y, C.cutConvKernel m φ (x,y) (f y) ∂volume) = _
      rw [← (Lam.bilLinear (b x)).integral_comp_comm (C.cutConvKernel_integrable m φ hf x),← integral_smul]
      apply integral_congr_ae
      refine .of_forall fun y => ?_
      change C.volumeDensity x • Lam.bil V (b x) (C.cutConvKernel m φ (x,y) (f y)) =
        (C.volumeDensity x : ℂ) • Lam.bil V (Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x)) (f y)
      rw [Lam.bilTranspose_apply,Complex.coe_smul]
    _ = (∫ y, ∫ x, L (x,y) (b x) (f y) ∂volume ∂volume) := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      refine .of_forall fun y => ?_
      change (∫ x, L (x,y) (b x) (f y) ∂volume) = C.volumeDensity y • Lam.bil V (C.cutConvDualRaw m φ b y) (f y)
      unfold cutConvDualRaw
      rw [Lam.bil_rsmul_left,← Complex.coe_smul,smul_eq_mul,← mul_assoc,← Complex.ofReal_mul,
        mul_inv_cancel₀ (C.volumeDensity_pos y).ne',Complex.ofReal_one,one_mul,Lam.bil_comm]
      change (∫ x, L (x,y) (b x) (f y) ∂volume) =
        Lam.bilLinear (f y) (∫ x, C.volumeDensity x • Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x) ∂volume)
      rw [← (Lam.bilLinear (f y)).integral_comp_comm (C.cutConvDual_integrable_locallyIntegrable hm hm0 φ hb' y)]
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      change (C.volumeDensity x : ℂ) • Lam.bil V (Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x)) (f y) =
        Lam.bil V (f y) (C.volumeDensity x • Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x))
      rw [Lam.bil_rsmul_right,Lam.bil_comm V (f y),Complex.coe_smul]
      exact RCLike.real_smul_eq_coe_mul _ _

end Chart
end Bost.Lafforgue
