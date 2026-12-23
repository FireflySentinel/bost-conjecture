module

public import Bost.Amenable.HigsonKasparovDeformationC0Compact

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped ENNReal BoundedContinuousFunction ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def scaleFunction (f : E →ᵇ ℂ) (a : ℝ) : E →ᵇ ℂ :=
  boundedOf (fun x => f (a • x)) (f.continuous.comp (continuous_const.smul continuous_id))
    ‖f‖ (fun _ => f.norm_coe_le_norm _)

theorem scaleFunction_apply (f : E →ᵇ ℂ) (a : ℝ) (x : E) : scaleFunction f a x = f (a • x) := rfl

theorem norm_scaleFunction_le (f : E →ᵇ ℂ) (a : ℝ) : ‖scaleFunction f a‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun _ => f.norm_coe_le_norm _

theorem scaleFunction_vanishes (f : E →ᵇ ℂ) (hf : Vanishes f) (a : ℝ) (ha : a ≠ 0) :
    Vanishes (scaleFunction f a) := by
  intro ε hε
  obtain ⟨R,hR,hfar⟩ := hf ε hε
  refine ⟨R/|a|,div_pos hR (abs_pos.mpr ha),fun x hx => ?_⟩
  change ‖f (a • x)‖ ≤ ε
  apply hfar
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact (div_lt_iff₀ (abs_pos.mpr ha)).mp hx

theorem continuousAt_scaleFunction (f : C₀(E,ℂ)) (a₀ : ℝ) (ha₀ : a₀ ≠ 0) :
    ContinuousAt (scaleFunction f.toBCF) a₀ := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR,hfar⟩ := c0_vanishes f (ε/4) (by positivity)
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp (ZeroAtInftyContinuousMap.uniformContinuous f)
    (ε/2) (half_pos hε)
  let M := 2*R/|a₀|+1
  have hM : 0 < M := by dsimp [M]; positivity
  filter_upwards [Metric.ball_mem_nhds a₀ (half_pos (abs_pos.mpr ha₀)),
    Metric.ball_mem_nhds a₀ (div_pos hδ (by linarith : 0 < M+1))] with a ha h'a
  rw [Metric.mem_ball,Real.dist_eq] at ha h'a
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro x
  rw [scaleFunction_apply,scaleFunction_apply,dist_eq_norm]
  by_cases hx : ‖x‖ ≤ M
  · have h : dist (a • x) (a₀ • x) < δ := by
      rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
      have hp := (lt_div_iff₀ (by linarith : 0 < M+1)).mp h'a
      calc
        _ ≤ |a-a₀| * (M+1) := mul_le_mul_of_nonneg_left (hx.trans (by linarith)) (abs_nonneg _)
        _ < δ := hp
    have h' := hclose h
    rw [dist_eq_norm] at h'
    exact h'.le
  · have hxa : R < ‖a • x‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      have habs : |a₀|/2 ≤ |a| := by
        linarith [(abs_sub_abs_le_abs_sub a₀ a),abs_sub_comm a₀ a]
      have hxM : M < ‖x‖ := lt_of_not_ge hx
      have hR' : R < (|a₀|/2)*‖x‖ := by
        dsimp [M] at hxM
        have hb := (div_lt_iff₀ (abs_pos.mpr ha₀)).mp (show 2*R/|a₀| < ‖x‖ from by linarith)
        nlinarith
      exact hR'.trans_le (mul_le_mul_of_nonneg_right habs (norm_nonneg _))
    have hxa₀ : R < ‖a₀ • x‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      have hxa' := (div_lt_iff₀ (abs_pos.mpr ha₀)).mp (show 2*R/|a₀| < ‖x‖ from by dsimp [M] at hx; linarith [lt_of_not_ge hx])
      nlinarith
    calc
      _ ≤ ‖f (a • x)‖+‖f (a₀ • x)‖ := norm_sub_le _ _
      _ ≤ ε/4+ε/4 := add_le_add (hfar _ hxa) (hfar _ hxa₀)
      _ = ε/2 := by ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def quantizeElementary (f g : C₀(E,ℂ)) (a : ℝ) : L2 E →L[ℂ] L2 E :=
  mulOp f.toBCF * multiplier (scaleFunction g.toBCF a)

theorem quantizeElementary_compact (f g : C₀(E,ℂ)) (a : ℝ) (ha : a ≠ 0) :
    IsCompactOperator (quantizeElementary f g a) :=
  local_compact_vanish _ _ (c0_vanishes f) (scaleFunction_vanishes g.toBCF (c0_vanishes g) a ha)

theorem continuousAt_quantizeElementary (f g : C₀(E,ℂ)) (a : ℝ) (ha : a ≠ 0) :
    ContinuousAt (quantizeElementary f g) a :=
  continuousAt_const.mul (multiplierCLM.continuous.continuousAt.comp (continuousAt_scaleFunction g a ha))

end Bost.Amenable.HigsonKasparov.Deformation
