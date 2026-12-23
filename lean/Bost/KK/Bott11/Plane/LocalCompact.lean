module

public import Bost.KK.Bott11.Plane.Fourier
public import Bost.KK.Bott11.Plane.KernelField
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

@[expose] public section
noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction FourierTransform SchwartzMap ComplexConjugate ContDiff
open MeasureTheory Filter Set ContinuousLinearMap Topology FourierTransform

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

def phase (x y : Euc) : ℂ := Complex.exp ((↑(2*Real.pi*⟪y,x⟫_ℝ):ℂ)*Complex.I)

theorem phase_norm (x y : Euc) : ‖phase x y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_phase : Continuous (fun z : Euc × Euc => phase z.1 z.2) := by unfold phase; fun_prop

variable (s : Euc →ᵇ ℂ) (hs : HasCompactSupport s)

include hs in
theorem kernel_memLp (x : Euc) : MemLp (fun y => star (s y*phase x y)) 2 volume := by
  apply (s.continuous.memLp_of_hasCompactSupport hs).of_le_mul (c := 1) (((s.continuous.mul (continuous_phase.comp (continuous_const.prodMk continuous_id))).star).aestronglyMeasurable)
  exact .of_forall fun y => by simp [phase_norm]

def kernelVector (x : Euc) : H := (kernel_memLp s hs x).toLp _

theorem kernelVector_ae (x : Euc) : ⇑(kernelVector s hs x) =ᵐ[volume] fun y => star (s y*phase x y) := MemLp.coeFn_toLp _

theorem kernelVector_norm (x : Euc) : ‖kernelVector s hs x‖ ≤ ‖window s hs‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [kernelVector_ae s hs x,window_ae s hs] with y h h'
  simp [h,h',phase_norm]

theorem kernelVector_continuous : Continuous (kernelVector s hs) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε/(‖window s hs‖+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hnear : ∀ᶠ x' in 𝓝 x, ∀ y ∈ tsupport s, ‖phase x' y-phase x y‖ < δ := by
    apply hs.eventually_forall_of_forall_eventually
    intro y hy
    have hc : Continuous (fun z : Euc × Euc => ‖phase z.1 z.2-phase x z.2‖) := (continuous_phase.sub (continuous_phase.comp (continuous_const.prodMk continuous_snd))).norm
    have h := (hc.tendsto (x,y)).eventually_lt_const (show ‖phase x y-phase x y‖ < δ by simpa using hδ)
    exact h
  filter_upwards [hnear] with x' hx'
  rw [dist_eq_norm]
  have h : ‖kernelVector s hs x' - kernelVector s hs x‖ ≤ δ * ‖window s hs‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [kernelVector_ae s hs x',kernelVector_ae s hs x,Lp.coeFn_sub (kernelVector s hs x') (kernelVector s hs x),window_ae s hs] with y h1 h2 h3 h4
    rw [h3,Pi.sub_apply,h1,h2,h4,← star_sub,← mul_sub,norm_star,norm_mul,mul_comm ‖s y‖]
    by_cases hy : y ∈ tsupport s
    · exact mul_le_mul_of_nonneg_right (hx' y hy).le (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hy]
  exact h.trans_lt (by dsimp [δ]; rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]; nlinarith)

theorem kernelVector_inner (x : Euc) (v : H) : ⟪kernelVector s hs x,v⟫_ℂ = ∫ y, phase x y * (s y*v y) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernelVector_ae s hs x] with y h
  simp [h,RCLike.inner_apply,mul_comm,mul_left_comm]

def smoothWindowSchwartz (hsm : ContDiff ℝ ∞ s) (u : 𝓢(Euc,ℂ)) : 𝓢(Euc,ℂ) := by
  let v : 𝓢(Euc,ℂ) := 𝓕 u
  have hc : HasCompactSupport (fun y => s y*v y) :=
    hs.mono (Function.support_mul_subset_left (s : Euc → ℂ) (v : Euc → ℂ))
  exact hc.toSchwartzMap (hsm.mul (v.smooth (⊤ : ℕ∞)))

theorem smoothWindowSchwartz_apply (hsm : ContDiff ℝ ∞ s) (u : 𝓢(Euc,ℂ)) (x : Euc) :
    smoothWindowSchwartz s hs hsm u x = s x * (𝓕 u : 𝓢(Euc,ℂ)) x := rfl

theorem mul_fourier_eq_smoothWindow (hsm : ContDiff ℝ ∞ s) (u : 𝓢(Euc,ℂ)) :
    mulOp s (fourierEquiv (u.toLp 2 (volume : Measure Euc))) = (smoothWindowSchwartz s hs hsm u).toLp 2 (volume : Measure Euc) := by
  have hu : fourierEquiv (u.toLp 2 (volume : Measure Euc)) = (𝓕 u).toLp 2 (volume : Measure Euc) := SchwartzMap.toLp_fourier_eq u
  rw [hu]
  apply Lp.ext
  filter_upwards [mulOp_ae s ((𝓕 u).toLp 2 (volume : Measure Euc)),(𝓕 u).coeFn_toLp 2,
    (smoothWindowSchwartz s hs hsm u).coeFn_toLp 2] with t h h1 h2
  rw [h,h1,h2,smoothWindowSchwartz_apply]

theorem multiplier_smoothWindow (hsm : ContDiff ℝ ∞ s) (u : 𝓢(Euc,ℂ)) :
    multiplier s (u.toLp 2 (volume : Measure Euc)) = (𝓕⁻ (smoothWindowSchwartz s hs hsm u)).toLp 2 (volume : Measure Euc) := by
  apply fourierEquiv.injective
  rw [multiplier,transfer_repr,mul_fourier_eq_smoothWindow s hs hsm]
  change _ = 𝓕 ((𝓕⁻ (smoothWindowSchwartz s hs hsm u)).toLp 2 (volume : Measure Euc))
  rw [SchwartzMap.toLp_fourier_eq,fourier_fourierInv_eq]

variable (f : Euc →ᵇ ℂ) (hf : HasCompactSupport f)

abbrev kernelField : H →L[ℂ] H :=
  fieldOp f hf (kernelVector s hs) (kernelVector_continuous s hs) ‖window s hs‖ (kernelVector_norm s hs)

theorem smoothWindow_fourierIntegral (hsm : ContDiff ℝ ∞ s) (u : 𝓢(Euc,ℂ)) (t : Euc) :
    (𝓕⁻ (smoothWindowSchwartz s hs hsm u) : 𝓢(Euc,ℂ)) t =
      ⟪kernelVector s hs t,fourierEquiv (u.toLp 2 (volume : Measure Euc))⟫_ℂ := by
  rw [kernelVector_inner]
  let g : 𝓢(Euc,ℂ) := smoothWindowSchwartz s hs hsm u
  change (𝓕⁻ g : 𝓢(Euc,ℂ)) t = _
  rw [show (𝓕⁻ g : 𝓢(Euc,ℂ)) t = 𝓕⁻ (g : Euc → ℂ) t from
    congrFun (SchwartzMap.fourierInv_coe g) t,Real.fourierInv_eq']
  apply integral_congr_ae
  have hu : fourierEquiv (u.toLp 2 (volume : Measure Euc)) = (𝓕 u).toLp 2 (volume : Measure Euc) := SchwartzMap.toLp_fourier_eq u
  rw [hu]
  filter_upwards [(𝓕 u).coeFn_toLp 2] with y hy
  rw [hy]
  rfl

theorem kernelField_schwartz (hsm : ContDiff ℝ ∞ s) (u : 𝓢(Euc,ℂ)) :
    mulOp f (multiplier s (u.toLp 2 (volume : Measure Euc))) = kernelField s hs f hf (fourierEquiv (u.toLp 2 (volume : Measure Euc))) := by
  rw [multiplier_smoothWindow s hs hsm]
  let g : 𝓢(Euc,ℂ) := smoothWindowSchwartz s hs hsm u
  change mulOp f ((𝓕⁻ g).toLp 2 (volume : Measure Euc)) = kernelField s hs f hf (fourierEquiv (u.toLp 2 (volume : Measure Euc)))
  apply Lp.ext
  have hfield : ⇑(kernelField s hs f hf (fourierEquiv (u.toLp 2 (volume : Measure Euc)))) =ᵐ[volume]
      fun t => f t * ⟪kernelVector s hs t,fourierEquiv (u.toLp 2 (volume : Measure Euc))⟫_ℂ :=
    fieldOp_ae f hf (kernelVector s hs) (kernelVector_continuous s hs) ‖window s hs‖
      (kernelVector_norm s hs) (fourierEquiv (u.toLp 2 (volume : Measure Euc)))
  filter_upwards [mulOp_ae f ((𝓕⁻ g).toLp 2 (volume : Measure Euc)),(𝓕⁻ g).coeFn_toLp 2,hfield] with t h h1 h2
  rw [h,h1,h2]
  exact congrArg (fun z : ℂ => f t * z) (smoothWindow_fourierIntegral s hs hsm u t)

include hf hs in
theorem local_compact_smooth (hsm : ContDiff ℝ ∞ s) : IsCompactOperator (mulOp f * multiplier s) := by
  let A : H →L[ℂ] H := kernelField s hs f hf
  have hA : IsCompactOperator A :=
    fieldOp_compact f hf (kernelVector s hs) (kernelVector_continuous s hs) ‖window s hs‖ (kernelVector_norm s hs)
  have he : mulOp f * multiplier s = A.comp fourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext1 v
    refine DenseRange.induction_on (p := fun v : H => (mulOp f * multiplier s) v =
      (A.comp fourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap) v)
      (SchwartzMap.denseRange_toLpCLM (E := Euc) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top) v ?_ ?_
    · exact isClosed_eq (mulOp f * multiplier s).continuous
        (A.comp fourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap).continuous
    intro u
    exact kernelField_schwartz s hs f hf hsm u
  rw [he]
  exact hA.comp_clm _

end Bost.KK.Bott11.Plane
