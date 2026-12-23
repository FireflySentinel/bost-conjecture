module

public import Bost.Lafforgue.Poincare.EquivariantKernelSmooth
public import Bost.Lafforgue.Poincare.EquivariantTestKernel

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def dualConvInput (m : V → ℝ) (b : V → Lam V) : V → Lam V :=
  fun x => (C.volumeDensity x*m x) • Lam.bilTranspose (C.frameTransport x 0) (b x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem dualConvInput_continuous {m : V → ℝ} (hm : Continuous m) {b : V → Lam V} (hb : Continuous b) :
    Continuous (C.dualConvInput m b) :=
  (C.continuous_absDet.mul hm).smul ((Lam.bilTransposeCLM.continuous.comp
    (C.frameTransport_continuous.comp (continuous_id.prodMk continuous_const))).clm_apply hb)

omit [MeasurableSpace V] [BorelSpace V] in
theorem dualConvInput_compactSupport {m : V → ℝ} (hm : HasCompactSupport m) (b : V → Lam V) :
    HasCompactSupport (C.dualConvInput m b) := by
  refine hm.mono fun x hx => ?_
  intro h
  apply hx
  simp [dualConvInput,h]

theorem cutConvDualRaw_eq_conv {m : V → ℝ} (hm : Continuous m) (φ : ContDiffBump (0:V))
    {b : V → Lam V} (hb : Continuous b) (y : V) :
    C.cutConvDualRaw m φ b y =
      (C.volumeDensity y)⁻¹ • Lam.bilTranspose (C.frameTransport 0 y)
        ((φ.normed (volume : Measure V) ⋆[lsmul ℝ ℝ,volume] C.dualConvInput m b) y) := by
  let L := Lam.bilTranspose (C.frameTransport 0 y)
  let u := C.dualConvInput m b
  let a := φ.normed (volume : Measure V)
  have hi : ConvolutionExistsAt a u y (lsmul ℝ ℝ) volume :=
    (φ.hasCompactSupport_normed (μ := (volume : Measure V))).convolutionExists_left (lsmul ℝ ℝ)
      (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous (C.dualConvInput_continuous hm hb).locallyIntegrable y
  have hswap : (a ⋆[lsmul ℝ ℝ,volume] u) y = ∫ x, a (y-x) • u x ∂volume :=
    convolution_lsmul_swap
  unfold cutConvDualRaw
  rw [hswap]
  change (C.volumeDensity y)⁻¹ • (∫ x, C.volumeDensity x • Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x) ∂volume) = _ • L (∫ x, a (y-x) • u x ∂volume)
  have hi' : Integrable (fun x => a (y-x) • u x) (volume : Measure V) := hi.integrable_swap
  rw [← L.integral_comp_comm hi']
  congr 1
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  have hφ : a (x-y) = a (y-x) := by rw [← neg_sub]; exact φ.normed_neg _
  have hF : C.frameTransport x y = (C.frameTransport x 0).comp (C.frameTransport 0 y) :=
    (C.frameTransport_comp x 0 y).symm
  change C.volumeDensity x • Lam.bilTranspose (((m x*a (x-y):ℝ):ℂ) • C.frameTransport x y) (b x) =
    L (a (y-x) • ((C.volumeDensity x*m x) • Lam.bilTranspose (C.frameTransport x 0) (b x)))
  have hT (c : ℂ) (T : Lam V →L[ℂ] Lam V) :
      Lam.bilTranspose (c • T) = c • Lam.bilTranspose T := Lam.bilTransposeCLM.map_smul c T
  rw [hφ,hT,hF,Lam.bilTranspose_comp,smul_apply,← Complex.coe_smul,map_smul_of_tower,map_smul_of_tower]
  change C.volumeDensity x • ((m x * a (y-x)) • L (Lam.bilTranspose (C.frameTransport x 0) (b x))) =
    a (y-x) • ((C.volumeDensity x*m x) • L (Lam.bilTranspose (C.frameTransport x 0) (b x)))
  simp only [smul_smul]
  congr 1
  ring

theorem smooth_dualConv_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    (T : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E))
    {L : V → E →L[ℂ] E}
    (hL : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L)
    {ρ : V → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hρ0 : ∀ x, ρ x ≠ 0)
    (φ : ContDiffBump (0:V)) {u : V → E} (hu : LocallyIntegrable u volume) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => (ρ y)⁻¹ • T (L y) ((φ.normed (volume : Measure V) ⋆[lsmul ℝ ℝ,volume] u) y)) := by
  have hT : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : V => T (L y)) :=
    (T.restrictScalars ℝ).contDiff.comp hL
  have hU : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ.normed (volume : Measure V) ⋆[lsmul ℝ ℝ,volume] u) :=
    (φ.hasCompactSupport_normed (μ := (volume : Measure V))).contDiff_convolution_left (lsmul ℝ ℝ)
      (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)) hu
  have hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : V => (T (L y)).restrictScalars ℝ) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap.contDiff.comp hT
  exact (hρ.inv hρ0).smul (hr.clm_apply hU)

theorem cutConvDualRaw_smooth {m : V → ℝ} (hm : Continuous m) (φ : ContDiffBump (0:V))
    {b : V → Lam V} (hb : Continuous b) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.cutConvDualRaw m φ b) := by
  have h : C.cutConvDualRaw m φ b = fun y => (C.volumeDensity y)⁻¹ • Lam.bilTranspose (C.frameTransport 0 y)
        ((φ.normed (volume : Measure V) ⋆[lsmul ℝ ℝ,volume] C.dualConvInput m b) y) :=
    funext (C.cutConvDualRaw_eq_conv hm φ hb)
  rw [h]
  exact smooth_dualConv_aux Lam.bilTransposeCLM
    (C.frameTransport_smooth.comp (contDiff_const.prodMk contDiff_id)) C.volumeDensity_smooth
    (fun y => (C.volumeDensity_pos y).ne') φ (C.dualConvInput_continuous hm hb).locallyIntegrable


theorem cutConvDualRaw_support {m : V → ℝ} {R : ℝ} (hm0 : ∀ x, R < ‖x‖ → m x = 0)
    (φ : ContDiffBump (0:V)) (b : V → Lam V) :
    Function.support (C.cutConvDualRaw m φ b) ⊆ Metric.closedBall (0:V) (R+φ.rOut) := by
  intro y hy
  by_contra h
  have hz (x : V) : (x,y) ∉ Metric.closedBall (0:V) R ×ˢ Metric.closedBall (0:V) (R+φ.rOut) := fun hx => h hx.2
  have he : (fun x => C.volumeDensity x • Lam.bilTranspose (C.cutConvKernel m φ (x,y)) (b x)) = (0 : V → Lam V) := by
    funext x
    rw [C.cutConvKernel_zero_outside hm0 φ (x,y) (hz x)]
    have h0 : Lam.bilTranspose (0 : Lam V →L[ℂ] Lam V) = 0 := Lam.bilTransposeCLM.map_zero
    rw [h0,zero_apply,smul_zero]
    rfl
  exact hy (by unfold cutConvDualRaw; rw [he]; change (C.volumeDensity y)⁻¹ • (∫ _ : V, (0 : Lam V) ∂volume) = 0; rw [integral_zero,smul_zero])

theorem cutConvDualRaw_compactSupport {m : V → ℝ} {R : ℝ} (hm0 : ∀ x, R < ‖x‖ → m x = 0)
    (φ : ContDiffBump (0:V)) (b : V → Lam V) : HasCompactSupport (C.cutConvDualRaw m φ b) :=
  HasCompactSupport.intro (isCompact_closedBall _ _) fun y hy => by
    by_contra h
    exact hy (C.cutConvDualRaw_support hm0 φ b h)

end Chart

end Bost.Lafforgue
