module

public import Bost.Amenable.HigsonKasparovDeformationFourier
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set Topology
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem mulOp_norm_ge_apply (f : E →ᵇ ℂ) (x : E) : ‖f x‖ ≤ ‖mulOp f‖ := by
  by_contra! h
  let c := (‖mulOp f‖+‖f x‖)/2
  have hc : ‖mulOp f‖ < c := by dsimp [c]; linarith
  have hcx : c < ‖f x‖ := by dsimp [c]; linarith
  have hcpos : 0 < c := (norm_nonneg _).trans_lt hc
  have hnear : ∀ᶠ y in 𝓝 x, c < ‖f y‖ :=
    f.continuous.norm.continuousAt.eventually (lt_mem_nhds hcx)
  obtain ⟨r,hr,hrf⟩ := Metric.eventually_nhds_iff.mp hnear
  let b := ball x r
  have hb : MeasurableSet b := Metric.isOpen_ball.measurableSet
  have hbtop : (volume : Measure E) b ≠ ∞ := measure_ball_lt_top.ne
  have hbpos : 0 < (volume : Measure E) b := measure_ball_pos volume x hr
  let u : L2 E := indicatorConstLp 2 hb hbtop (1:ℂ)
  have hu : 0 < ‖u‖ := by
    rw [show ‖u‖ = ‖(1:ℂ)‖*((volume : Measure E).real b)^(1/(2:ℝ≥0∞).toReal) from
      norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul]
    apply Real.rpow_pos_of_pos
    exact ENNReal.toReal_pos hbpos.ne' hbtop
  have hlow : ‖(c:ℂ) • u‖ ≤ ‖mulOp f u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_smul (c:ℂ) u,mulOp_ae f u,indicatorConstLp_coeFn (p:=2) (hs:=hb) (hμs:=hbtop) (c:=(1:ℂ))] with y h₁ h₂ h₃
    rw [h₁,Pi.smul_apply,h₂,h₃,smul_eq_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hcpos]
    by_cases hy : y ∈ b
    · exact mul_le_mul_of_nonneg_right (hrf hy).le (norm_nonneg _)
    · rw [indicator_of_notMem hy]
      simp
  have hcn : c*‖u‖ ≤ ‖mulOp f u‖ := by
    simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hcpos] using hlow
  have hupper := (mulOp f).le_opNorm u
  exact (not_le_of_gt hc) (le_of_mul_le_mul_right (hcn.trans hupper) hu)

theorem mulOp_norm_eq (f : E →ᵇ ℂ) : ‖mulOp f‖=‖f‖ :=
  le_antisymm (mulOp_norm f) ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (mulOp_norm_ge_apply f))

end Bost.Amenable.HigsonKasparov.Deformation
