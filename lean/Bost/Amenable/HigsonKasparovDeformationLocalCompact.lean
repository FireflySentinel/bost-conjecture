module

public import Bost.Amenable.HigsonKasparovDeformationKernelField
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

@[expose] public section
noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction FourierTransform SchwartzMap ComplexConjugate ContDiff
open MeasureTheory Filter Set ContinuousLinearMap Topology FourierTransform

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def phase (x y : E) : ℂ := Complex.exp ((↑(2*Real.pi*⟪y,x⟫_ℝ):ℂ)*Complex.I)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem phase_norm (x y : E) : ‖phase x y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_phase : Continuous (fun z : E × E => phase z.1 z.2) := by unfold phase; fun_prop

variable (s : E →ᵇ ℂ) (hs : HasCompactSupport s)

include hs in
theorem kernel_memLp (x : E) : MemLp (fun y => star (s y*phase x y)) 2 volume := by
  apply (s.continuous.memLp_of_hasCompactSupport hs).of_le_mul (c := 1) (((s.continuous.mul (continuous_phase.comp (continuous_const.prodMk continuous_id))).star).aestronglyMeasurable)
  exact .of_forall fun y => by simp [phase_norm]

def kernelVector (x : E) : L2 E := (kernel_memLp s hs x).toLp _

theorem kernelVector_ae (x : E) : ⇑(kernelVector s hs x) =ᵐ[volume] fun y => star (s y*phase x y) := MemLp.coeFn_toLp _

theorem kernelVector_norm (x : E) : ‖kernelVector s hs x‖ ≤ ‖window s hs‖ := by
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
    have hc : Continuous (fun z : E × E => ‖phase z.1 z.2-phase x z.2‖) := (continuous_phase.sub (continuous_phase.comp (continuous_const.prodMk continuous_snd))).norm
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

theorem kernelVector_inner (x : E) (v : L2 E) : ⟪kernelVector s hs x,v⟫_ℂ = ∫ y, phase x y * (s y*v y) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernelVector_ae s hs x] with y h
  simp [h,RCLike.inner_apply,mul_comm,mul_left_comm]

include hs in
def smoothFrequencyProduct (hsm : ContDiff ℝ ∞ s) (u : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  let hc : HasCompactSupport (fun y => s y*(𝓕 u) y) := hs.mono (Function.support_mul_subset_left _ _)
  hc.toSchwartzMap (hsm.mul ((𝓕 u).smooth (⊤ : ℕ∞)))

include hs in
theorem smoothFrequencyProduct_lp (hsm : ContDiff ℝ ∞ s) (u : 𝓢(E,ℂ)) :
    mulOp s (fourierEquiv (u.toLp 2)) = (smoothFrequencyProduct s hs hsm u).toLp 2 := by
  change mulOp s (𝓕 (u.toLp 2)) = _
  rw [SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [mulOp_ae s ((𝓕 u).toLp 2),(𝓕 u).coeFn_toLp 2,
    (smoothFrequencyProduct s hs hsm u).coeFn_toLp 2] with t h h1 h2
  rw [h,h1,h2]
  rfl

include hs in
theorem smoothFrequencyProduct_multiplier (hsm : ContDiff ℝ ∞ s) (u : 𝓢(E,ℂ)) :
    multiplier s (u.toLp 2) = (𝓕⁻ (smoothFrequencyProduct s hs hsm u)).toLp 2 := by
  apply fourierEquiv.injective
  rw [multiplier,transfer_repr,smoothFrequencyProduct_lp s hs hsm]
  change _ = 𝓕 ((𝓕⁻ (smoothFrequencyProduct s hs hsm u)).toLp 2)
  rw [SchwartzMap.toLp_fourier_eq,fourier_fourierInv_eq]

variable (f : E →ᵇ ℂ) (hf : HasCompactSupport f)

def localizedFourierKernel : L2 E →L[ℂ] L2 E :=
  fieldOp f hf (kernelVector s hs) (kernelVector_continuous s hs) ‖window s hs‖ (kernelVector_norm s hs)

theorem localizedFourierKernel_ae (v : L2 E) : ⇑(localizedFourierKernel s hs f hf v) =ᵐ[volume]
    fun t => f t * ⟪kernelVector s hs t,v⟫_ℂ := fieldOp_ae _ _ _ _ _ _ _

include hf hs in
theorem localizedFourierKernel_schwartz (hsm : ContDiff ℝ ∞ s) (u : 𝓢(E,ℂ)) :
    (mulOp f * multiplier s) (u.toLp 2) = localizedFourierKernel s hs f hf (fourierEquiv (u.toLp 2)) := by
  let g := smoothFrequencyProduct s hs hsm u
  rw [mul_apply_eq_comp,smoothFrequencyProduct_multiplier s hs hsm]
  apply Lp.ext
  filter_upwards [mulOp_ae f ((𝓕⁻ g).toLp 2),(𝓕⁻ g).coeFn_toLp 2,
    localizedFourierKernel_ae s hs f hf (fourierEquiv (u.toLp 2))] with t h h1 h2
  rw [h,h1,h2,kernelVector_inner]
  congr 1
  rw [show (𝓕⁻ g : 𝓢(E,ℂ)) t = 𝓕⁻ (g : E → ℂ) t from congrFun (SchwartzMap.fourierInv_coe g) t,Real.fourierInv_eq']
  apply integral_congr_ae
  have hu : fourierEquiv (u.toLp 2) = (𝓕 u).toLp 2 := SchwartzMap.toLp_fourier_eq u
  rw [hu]
  filter_upwards [(𝓕 u).coeFn_toLp 2] with y hy
  rw [hy]
  rfl

include hf hs in
theorem local_compact_smooth (hsm : ContDiff ℝ ∞ s) : IsCompactOperator (mulOp f * multiplier s) := by
  let A := localizedFourierKernel s hs f hf
  have hA : IsCompactOperator A := fieldOp_compact _ _ _ _ _ _
  let B := A.comp fourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have he : mulOp f * multiplier s = B := by
    apply ContinuousLinearMap.ext
    intro v
    apply DenseRange.induction_on (p := fun v : L2 E => (mulOp f * multiplier s) v = B v)
      (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top) v
    · exact isClosed_eq (mulOp f * multiplier s).continuous B.continuous
    · exact localizedFourierKernel_schwartz s hs f hf hsm
  rw [he]
  exact hA.comp_clm _

end Bost.Amenable.HigsonKasparov.Deformation
