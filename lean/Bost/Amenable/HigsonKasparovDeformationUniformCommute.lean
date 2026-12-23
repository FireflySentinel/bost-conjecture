module

public import Bost.Amenable.HigsonKasparovDeformationConvolution

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology Metric ContinuousLinearMap
open scoped ENNReal InnerProductSpace BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E]

def translateFunction (f : E →ᵇ ℂ) (a : E) : E →ᵇ ℂ :=
  boundedOf (fun x => f (x+a)) (f.continuous.comp (continuous_id.add continuous_const)) ‖f‖
    (fun _ => f.norm_coe_le_norm _)

theorem translateFunction_apply (f : E →ᵇ ℂ) (a x : E) :
    translateFunction f a x = f (x+a) := rfl

theorem norm_translateFunction_le (f : E →ᵇ ℂ) (a : E) : ‖translateFunction f a‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun _ => f.norm_coe_le_norm _

theorem translateFunction_zero (f : E →ᵇ ℂ) : translateFunction f 0=f := by
  apply BoundedContinuousFunction.ext
  intro x
  rw [translateFunction_apply,add_zero]

theorem continuous_translateFunction (f : E →ᵇ ℂ) (hf : UniformContinuous f) :
    Continuous (translateFunction f) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp hf (ε/2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds a hδ] with b hb
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro x
  rw [translateFunction_apply,translateFunction_apply]
  apply (h _).le
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← dist_eq_norm]
  exact Metric.mem_ball.mp hb

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem shift_mul_uniform_bound (f : E →ᵇ ℂ) (a : E) (u : L2 E) :
    ‖shiftOp a (mulOp f u)-mulOp f (shiftOp a u)‖ ≤ ‖translateFunction f a-f‖*‖u‖ := by
  have hc := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae (mulOp_ae f u)
  have h : ‖shiftOp a (mulOp f u)-mulOp f (shiftOp a u)‖ ≤ ‖translateFunction f a-f‖*‖shiftOp a u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [shiftOp_ae a (mulOp f u),shiftOp_ae a u,mulOp_ae f (shiftOp a u),
      Lp.coeFn_sub (shiftOp a (mulOp f u)) (mulOp f (shiftOp a u)),hc] with x h₁ h₂ h₃ h₄ h₅
    rw [h₄,Pi.sub_apply,h₁,h₃,h₅,h₂,← sub_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (translateFunction f a-f).norm_coe_le_norm x
  exact h.trans_eq (congrArg (fun r : ℝ => ‖translateFunction f a-f‖*r) ((shift a).norm_map u))

variable (k : E → ℂ) (hk : Continuous k) (hki : Integrable k)
  (f : E →ᵇ ℂ) (hf : UniformContinuous f)

def uniformCommutatorBound (a : ℝ) : ℝ := ∫ v, ‖k v‖*‖translateFunction f (-a • v)-f‖

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_translateFunction_sub_le (v : E) : ‖translateFunction f v-f‖ ≤ 2*‖f‖ :=
  (norm_sub_le _ _).trans ((add_le_add_left (norm_translateFunction_le f v) ‖f‖).trans_eq (two_mul _).symm)

include hk hki hf in
theorem uniformCommutatorBound_integrable (a : ℝ) :
    Integrable (fun v => ‖k v‖*‖translateFunction f (-a • v)-f‖) := by
  apply (hki.norm.mul_const (2*‖f‖)).mono
  · have hs : Continuous (fun v : E => -a • v) := continuous_const.smul continuous_id
    have ht : Continuous (fun v : E => translateFunction f (-a • v)-f) := ((continuous_translateFunction f hf).comp hs).sub continuous_const
    exact hk.norm.mul ht.norm |>.aestronglyMeasurable
  · exact .of_forall fun v => by
      change ‖‖k v‖*‖translateFunction f (-a • v)-f‖‖ ≤ ‖‖k v‖*(2*‖f‖)‖
      rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_translateFunction_sub_le f _) (norm_nonneg _)

include hk hki hf in
theorem continuous_uniformCommutatorBound : Continuous (uniformCommutatorBound k f) := by
  apply continuous_of_dominated (bound:=fun v => ‖k v‖*(2*‖f‖))
  · intro a
    exact (uniformCommutatorBound_integrable k hk hki f hf a).aestronglyMeasurable
  · intro a
    exact .of_forall fun v => by
      change ‖‖k v‖*‖translateFunction f (-a • v)-f‖‖ ≤ _
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_translateFunction_sub_le f _) (norm_nonneg _)
  · exact hki.norm.mul_const _
  · exact .of_forall fun v => continuous_const.mul (((continuous_translateFunction f hf).comp
      (continuous_id.neg.smul continuous_const)).sub continuous_const).norm

theorem uniformCommutatorBound_zero : uniformCommutatorBound k f 0 = 0 := by
  rw [uniformCommutatorBound]
  have h (v : E) : ‖k v‖*‖translateFunction f (-(0:ℝ) • v)-f‖=0 := by
    rw [neg_zero,zero_smul,translateFunction_zero,sub_self,norm_zero,mul_zero]
  simp only [h,integral_zero]

include hf in
theorem convolution_commutator_uniform_bound (a : ℝ) :
    ‖convolutionOp k hk hki a * mulOp f - mulOp f * convolutionOp k hk hki a‖ ≤ uniformCommutatorBound k f a := by
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro u
  have hi := integrable_convolutionIntegrand k hk hki a (mulOp f u)
  have hj := (mulOp f).integrable_comp (integrable_convolutionIntegrand k hk hki a u)
  rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,convolutionOp_apply,convolutionOp_apply,
    ← (mulOp f).integral_comp_comm (integrable_convolutionIntegrand k hk hki a u),← integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hD := (uniformCommutatorBound_integrable k hk hki f hf a).mul_const ‖u‖
  refine (integral_mono_ae (hi.sub hj).norm hD (.of_forall fun v => ?_)).trans_eq ?_
  · change ‖convolutionIntegrand k a (mulOp f u) v-mulOp f (convolutionIntegrand k a u v)‖ ≤ _
    rw [convolutionIntegrand,convolutionIntegrand,map_smul,← smul_sub,norm_smul]
    refine (mul_le_mul_of_nonneg_left (shift_mul_uniform_bound f (-a • v) u) (norm_nonneg _)).trans_eq ?_
    ring
  · change (∫ v, (‖k v‖*‖translateFunction f (-a • v)-f‖)*‖u‖) = (∫ v, ‖k v‖*‖translateFunction f (-a • v)-f‖)*‖u‖
    rw [integral_mul_const]

include hf in
theorem convolution_commutator_tendsto :
    Tendsto (fun a : ℝ => convolutionOp k hk hki a * mulOp f-mulOp f * convolutionOp k hk hki a) (𝓝 0) (𝓝 0) := by
  apply squeeze_zero_norm (a:=uniformCommutatorBound k f)
  · exact convolution_commutator_uniform_bound k hk hki f hf
  · have h := (continuous_uniformCommutatorBound k hk hki f hf).tendsto 0
    rw [uniformCommutatorBound_zero] at h
    exact h

end Bost.Amenable.HigsonKasparov.Deformation
