module

public import Bost.KK.BottDirac.Spinor
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Normed.Module.RCLike.Basic

@[expose] public section
noncomputable section
open scoped ENNReal
open MeasureTheory TopologicalSpace
open Bost.KK.BottClifford

namespace Bost.KK.BottDirac

variable (𝕜 : Type) [RCLike 𝕜]

instance instSeparableEucL2 : SeparableSpace (EucL2 𝕜) := by
  have hi : Isometry (frontScalar 𝕜) := AddMonoidHomClass.isometry_of_norm _ (frontScalar_norm 𝕜)
  let : SecondCountableTopology 𝕜 := hi.isEmbedding.secondCountableTopology
  let : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

theorem spinor_separable : SeparableSpace (HS 𝕜) := by infer_instance

instance instSeparableHS : SeparableSpace (HS 𝕜) := spinor_separable 𝕜

theorem exists_euc_unit : ∃ x : EucL2 𝕜, ‖x‖ = 1 := by
  let s := Metric.ball (0 : Euc) 1
  have hmeas : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hfin : volume s ≠ ∞ := measure_ball_lt_top.ne
  have hpos : 0 < volume s := Metric.measure_ball_pos volume 0 zero_lt_one
  let v : EucL2 𝕜 := indicatorConstLp 2 hmeas hfin (1:𝕜)
  have hn : ‖v‖ ≠ 0 := by
    rw [show ‖v‖ = ‖indicatorConstLp 2 hmeas hfin (1:𝕜)‖ by rfl,norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul]
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin) _).ne'
  exact ⟨(‖v‖⁻¹:𝕜) • v,norm_smul_inv_norm (norm_ne_zero_iff.1 hn)⟩

theorem exists_spinor_unit : ∃ v : HS 𝕜, ‖v‖ = 1 := by
  obtain ⟨x,hx⟩ := exists_euc_unit 𝕜
  refine ⟨PiLp.single (β := fun _ : Spin => EucL2 𝕜) 2 (0,0) x,?_⟩
  simpa using hx

end Bost.KK.BottDirac
