module

public import Bost.Amenable.HigsonKasparovGaussianWidths

@[expose] public noncomputable section

open Filter Set Topology MeasureTheory ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def heatPositionWidth (t : Time) : ℝ := mehlerPositionWidth (heatWidth t) (heatDecay t)

def heatMomentumWidth (t : Time) : ℝ := mehlerMomentumWidth (heatWidth t) (heatDecay t)

theorem heatPositionWidth_pos (t : Time) : 0<heatPositionWidth t :=
  mehlerPositionWidth_pos _ _ (heatWidth_pos t) (heatDecay_mem t)

theorem heatMomentumWidth_pos (t : Time) : 0<heatMomentumWidth t :=
  mehlerMomentumWidth_pos _ _ (heatWidth_pos t) (heatDecay_mem t)

private theorem continuous_heatWidth : Continuous fun t : Time => heatWidth t := by
  unfold heatWidth
  exact (continuous_const.mul continuous_subtype_val).inv₀ fun t =>
    mul_ne_zero (by norm_num) (time_ne_zero t)

private theorem continuous_heatDecay : Continuous fun t : Time => heatDecay t := by
  unfold heatDecay
  fun_prop

theorem continuous_heatPositionWidth : Continuous heatPositionWidth := by
  unfold heatPositionWidth mehlerPositionWidth
  refine (continuous_heatWidth.mul (continuous_const.sub continuous_heatDecay)).div
    (continuous_const.add continuous_heatDecay) ?_
  exact fun t => (add_pos (by norm_num) (Real.exp_pos _)).ne'

theorem continuous_heatMomentumWidth : Continuous heatMomentumWidth := by
  unfold heatMomentumWidth mehlerMomentumWidth
  refine (continuous_const.mul (continuous_const.sub (continuous_heatDecay.pow 2))).div
    ((continuous_const.mul continuous_heatWidth).mul continuous_heatDecay) ?_
  exact fun t => mul_ne_zero (mul_ne_zero (by norm_num) (heatWidth_pos t).ne') (Real.exp_pos _).ne'

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gaussianBounded_as_scale (b : ℝ) (hb : 0≤b) :
    gaussianBounded (E:=E) b hb=scaleFunction (gaussianC0 1 zero_lt_one).toBCF (Real.sqrt b) := by
  rw [scaleFunction_gaussianC0]
  congr 1
  rw [one_mul,Real.sq_sqrt hb]

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_gaussianWidths {b : Time → ℝ} (hb : ∀ t, 0<b t) (h : Continuous b) :
    Continuous (fun t : Time => gaussianBounded (E:=E) (b t) (hb t).le) := by
  simp only [gaussianBounded_as_scale]
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (continuousAt_scaleFunction _ _ (Real.sqrt_pos.mpr (hb t)).ne').tendsto.comp
    (Real.continuous_sqrt.comp h).continuousAt

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_gaussianBounded_le (b : ℝ) (hb : 0≤b) : ‖gaussianBounded (E:=E) b hb‖≤1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro z
  rw [gaussianBounded_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb (sq_nonneg _)))

theorem norm_mehlerSandwich_le (t : Time) :
    ‖mehlerSandwich (E:=E) (heatWidth t) (heatDecay t) (heatWidth_pos t) (heatDecay_mem t)‖≤1 := by
  have hp := (mulOp_norm (gaussianBounded (E:=E) (heatPositionWidth t) (heatPositionWidth_pos t).le)).trans
    (norm_gaussianBounded_le _ _)
  have hm := (multiplier_norm (gaussianBounded (E:=E) (heatMomentumWidth t) (heatMomentumWidth_pos t).le)).trans
    (norm_gaussianBounded_le _ _)
  unfold mehlerSandwich
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _)
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hm))).trans hp)

def mehlerField : Time →ᵇ Operators E :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun t => mehlerSandwich (heatWidth t) (heatDecay t) (heatWidth_pos t) (heatDecay_mem t),by
      change Continuous fun t : Time =>
        (mulOpCLM (gaussianBounded (heatPositionWidth t) (heatPositionWidth_pos t).le)*
          multiplierCLM (gaussianBounded (heatMomentumWidth t) (heatMomentumWidth_pos t).le))*
          mulOpCLM (gaussianBounded (heatPositionWidth t) (heatPositionWidth_pos t).le)
      have hp := mulOpCLM.continuous.comp (continuous_gaussianWidths (E:=E)
        heatPositionWidth_pos continuous_heatPositionWidth)
      have hm := multiplierCLM.continuous.comp (continuous_gaussianWidths (E:=E)
        heatMomentumWidth_pos continuous_heatMomentumWidth)
      exact (hp.mul hm).mul hp⟩
    2 fun t s => by
      rw [dist_eq_norm,show (2:ℝ)=1+1 by norm_num]
      exact (norm_sub_le _ _).trans (add_le_add (norm_mehlerSandwich_le t) (norm_mehlerSandwich_le s))

def positionGaussian : C₀(E,ℂ) := gaussianC0 (1/2) (by norm_num)

def momentumGaussian : C₀(E,ℂ) := gaussianC0 (4*Real.pi^2) (by positivity)

private theorem tendsto_mehlerPosition :
    Tendsto (fun t : Time => mulOp (gaussianBounded (E:=E) (heatPositionWidth t) (heatPositionWidth_pos t).le))
      zeroFilter (𝓝 (mulOp positionGaussian.toBCF)) := by
  have h := ((continuousAt_scaleFunction (gaussianC0 (E:=E) 1 zero_lt_one) (Real.sqrt (1/2))
    (Real.sqrt_pos.mpr (by norm_num)).ne').tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp mehlerPositionWidth_tendsto))
  have he : scaleFunction (gaussianC0 (E:=E) 1 zero_lt_one).toBCF (Real.sqrt (1/2)) =
      positionGaussian.toBCF := by
    rw [positionGaussian,gaussianC0_toBCF]
    exact (gaussianBounded_as_scale (E:=E) (1/2) (by norm_num)).symm
  rw [he] at h
  exact mulOpCLM.continuous.continuousAt.tendsto.comp
    (h.congr fun t => (gaussianBounded_as_scale _ _).symm)

private def momentumScale (t : Time) : ℝ :=
  Real.sqrt ((heatMomentumWidth t/(t:ℝ)^2)/(4*Real.pi^2))

private theorem momentumScale_tendsto : Tendsto momentumScale zeroFilter (𝓝 1) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp
    (mehlerMomentumWidth_div_sq_tendsto.div_const (4*Real.pi^2))
  rw [div_self (by positivity : 4*Real.pi^2≠0),Real.sqrt_one] at h
  exact h

omit [MeasurableSpace E] [BorelSpace E] in
private theorem mehlerMomentum_as_frequency (t : Time) :
    gaussianBounded (E:=E) (heatMomentumWidth t) (heatMomentumWidth_pos t).le =
      scaleFunction (scaleFunction momentumGaussian.toBCF (momentumScale t)) t := by
  have h : scaleFunction (scaleFunction (momentumGaussian (E:=E)).toBCF (momentumScale t)) t=
      scaleFunction momentumGaussian.toBCF (momentumScale t*(t:ℝ)) := by
    apply BoundedContinuousFunction.ext
    intro z
    rw [scaleFunction_apply,scaleFunction_apply,scaleFunction_apply,smul_smul]
  rw [h,momentumGaussian,scaleFunction_gaussianC0]
  congr 1
  unfold momentumScale
  rw [mul_pow,Real.sq_sqrt (by have hpos := heatMomentumWidth_pos t; positivity)]
  field_simp [time_ne_zero t,Real.pi_ne_zero]

private theorem tendsto_mehlerMomentum_sub :
    Tendsto (fun t : Time => multiplier (gaussianBounded (E:=E) (heatMomentumWidth t) (heatMomentumWidth_pos t).le)-
      frequencyOp momentumGaussian t) zeroFilter (𝓝 0) := by
  apply squeeze_zero_norm (a:=fun t => ‖scaleFunction (momentumGaussian (E:=E)).toBCF (momentumScale t)-
    momentumGaussian.toBCF‖)
  · intro t
    rw [mehlerMomentum_as_frequency,frequencyOp]
    change ‖multiplierCLM _-multiplierCLM _‖ ≤ _
    rw [← map_sub,scaleFunction_sub]
    exact (multiplier_norm _).trans (norm_scaleFunction_le _ _)
  · have he : scaleFunction (momentumGaussian (E:=E)).toBCF 1=momentumGaussian.toBCF := by
      apply BoundedContinuousFunction.ext
      intro z
      rw [scaleFunction_apply,one_smul]
    have h := (continuousAt_scaleFunction (momentumGaussian (E:=E)) 1 one_ne_zero).tendsto.comp momentumScale_tendsto
    rw [he] at h
    simpa only [Function.comp_def,sub_self,norm_zero] using (h.sub (tendsto_const_nhds (x:=(momentumGaussian (E:=E)).toBCF))).norm

private theorem norm_sandwich_sub_le (M P M₀ P₀ : Operators E)
    (hM : ‖M‖≤1) (hP : ‖P‖≤1) (hM₀ : ‖M₀‖≤1) (hP₀ : ‖P₀‖≤1) :
    ‖M*P*M-M₀*P₀*M₀‖ ≤ ‖M-M₀‖+‖P-P₀‖+‖M-M₀‖ := by
  have hl : ‖(M-M₀)*P*M‖≤‖M-M₀‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hM).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hP)))
  have hm : ‖M₀*(P-P₀)*M‖≤‖P-P₀‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hM).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hM₀)))
  have hr : ‖M₀*P₀*(M-M₀)‖≤‖M-M₀‖ := (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hM₀).trans hP₀)))
  have e : M*P*M-M₀*P₀*M₀ = (M-M₀)*P*M+M₀*(P-P₀)*M+M₀*P₀*(M-M₀) := by
    simp only [sub_mul,mul_sub,mul_assoc]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hl hm)) hr)

private theorem tendsto_mehlerField_sub_sandwich :
    Tendsto (fun t : Time => mehlerField (E:=E) t -
      mulOp positionGaussian.toBCF*frequencyOp momentumGaussian t*mulOp positionGaussian.toBCF)
      zeroFilter (𝓝 0) := by
  let M (t : Time) := mulOp (gaussianBounded (E:=E) (heatPositionWidth t) (heatPositionWidth_pos t).le)
  let P (t : Time) := multiplier (gaussianBounded (E:=E) (heatMomentumWidth t) (heatMomentumWidth_pos t).le)
  let M₀ := mulOp (positionGaussian (E:=E)).toBCF
  let P₀ (t : Time) := frequencyOp (momentumGaussian (E:=E)) t
  have hM₀ : ‖M₀‖≤1 := by
    apply (mulOp_norm _).trans
    rw [positionGaussian,gaussianC0_toBCF]
    exact norm_gaussianBounded_le _ _
  have hP₀ (t : Time) : ‖P₀ t‖≤1 := by
    apply (norm_frequencyOp _ _).trans
    change ‖(momentumGaussian (E:=E)).toBCF‖≤1
    rw [momentumGaussian,gaussianC0_toBCF]
    exact norm_gaussianBounded_le _ _
  apply squeeze_zero_norm (a:=fun t => ‖M t-M₀‖+‖P t-P₀ t‖+‖M t-M₀‖)
  · intro t
    have hM := (mulOp_norm (gaussianBounded (E:=E) (heatPositionWidth t) (heatPositionWidth_pos t).le)).trans
      (norm_gaussianBounded_le _ _)
    have hP := (multiplier_norm (gaussianBounded (E:=E) (heatMomentumWidth t) (heatMomentumWidth_pos t).le)).trans
      (norm_gaussianBounded_le _ _)
    exact norm_sandwich_sub_le (M t) (P t) M₀ (P₀ t) hM hP hM₀ (hP₀ t)
  · have hm : Tendsto (fun t : Time => ‖M t-M₀‖) zeroFilter (𝓝 0) := by
      simpa only [M,M₀,sub_self,norm_zero] using ((tendsto_mehlerPosition (E:=E)).sub
        (tendsto_const_nhds (x:=mulOp (positionGaussian (E:=E)).toBCF))).norm
    have hp : Tendsto (fun t : Time => ‖P t-P₀ t‖) zeroFilter (𝓝 0) := by
      simpa only [norm_zero] using (tendsto_mehlerMomentum_sub (E:=E)).norm
    simpa only [add_zero] using (hm.add hp).add hm

private theorem tendsto_mehlerField_sub_quantize :
    Tendsto (fun t : Time => mehlerField (E:=E) t-
      quantizeElementary (positionGaussian*positionGaussian) momentumGaussian t) zeroFilter (𝓝 0) := by
  let f := positionGaussian (E:=E)
  let g := momentumGaussian (E:=E)
  have hc := (frequencyCommutator_tendsto f g).comp time_tendsto_zero
  have hm := (tendsto_const_nhds (x:=mulOp f.toBCF) (f:=zeroFilter)).mul hc
  have he (t : Time) : mehlerField (E:=E) t-quantizeElementary (f*f) g t =
      (mehlerField t-mulOp f.toBCF*frequencyOp g t*mulOp f.toBCF)+
        mulOp f.toBCF*frequencyCommutator f g t := by
    change mehlerField (E:=E) t-mulOp ((f*f).toBCF)*frequencyOp g t=_
    have he' : (f*f).toBCF=f.toBCF*f.toBCF := BoundedContinuousFunction.ext fun _ => rfl
    rw [he',mulOp_mul,frequencyCommutator]
    simp only [mul_sub,mul_assoc]
    abel
  refine Tendsto.congr (fun t => (he t).symm) ?_
  simpa only [Function.comp_def,mul_zero,add_zero] using (tendsto_mehlerField_sub_sandwich (E:=E)).add hm

def mehlerSection : Section E :=
  (c0Product (positionGaussian*positionGaussian) momentumGaussian,mehlerField)

theorem mehlerSection_in_deformation : mehlerSection (E:=E) ∈ deformationAlgebra := by
  let f := positionGaussian (E:=E)*positionGaussian
  let g := momentumGaussian (E:=E)
  have hdiff : mehlerSection (E:=E)-elementarySection f g ∈ vanishingSections := by
    refine ⟨?_,?_⟩
    · change c0Product f g-c0Product f g=0
      rw [sub_self]
    · change Tendsto (fun t : Time => mehlerField t-quantizeElementary f g t) zeroFilter (𝓝 0)
      exact tendsto_mehlerField_sub_quantize
  apply subset_closure
  apply mem_deformationCore_iff.mpr
  constructor
  · have h := Submodule.add_mem (coreModule : Submodule ℂ (Section E))
      (vanishing_le_core hdiff) (elementary_mem_core f g)
    have e : mehlerSection (E:=E)-elementarySection f g+elementarySection f g=mehlerSection :=
      Prod.ext (ZeroAtInftyContinuousMap.ext fun _ => sub_add_cancel _ _)
        (BoundedContinuousFunction.ext fun _ => sub_add_cancel _ _)
    exact (congrArg (· ∈ coreModule) e).mp h
  · intro t
    have hp : (gaussianC0 (E:=E) (heatPositionWidth t) (heatPositionWidth_pos t)).toBCF =
        gaussianBounded (heatPositionWidth t) (heatPositionWidth_pos t).le := gaussianC0_toBCF _ _
    have hm : (gaussianC0 (E:=E) (heatMomentumWidth t) (heatMomentumWidth_pos t)).toBCF =
        gaussianBounded (heatMomentumWidth t) (heatMomentumWidth_pos t).le := gaussianC0_toBCF _ _
    change IsCompactOperator ((mulOp (gaussianBounded (heatPositionWidth t) (heatPositionWidth_pos t).le)*
      multiplier (gaussianBounded (heatMomentumWidth t) (heatMomentumWidth_pos t).le))*
      mulOp (gaussianBounded (heatPositionWidth t) (heatPositionWidth_pos t).le) : Operators E)
    rw [← hp,← hm]
    exact (local_compact_vanish _ _ (c0_vanishes _) (c0_vanishes _)).comp_clm _

end Bost.Amenable.HigsonKasparov
