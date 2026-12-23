module

public import Bost.LocallyCompact.InvariantMean
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

open MeasureTheory Set

namespace Bost.Analytic.InvariantRUCMean

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]

noncomputable def ofHaar (μ : Measure G) [Measure.IsHaarMeasure μ] : InvariantRUCMean G := by
  have hi {f : G → ℝ} (hf : BoundedRightUniform f) : Integrable f μ :=
    hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let d := μ.real univ
  have hd : 0 < d := measureReal_univ_pos
  refine
    { eval := fun f => (∫ g, f g ∂μ) / d
      const := fun c => ?_
      add := fun hf hk => ?_
      smul := fun c {_} _ => ?_
      mono := fun hf hk hle => div_le_div_of_nonneg_right (integral_mono (hi hf) (hi hk) hle) hd.le
      left_invariant := fun g {_} _ => ?_ }
  · rw [integral_const, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hd.ne']
  · rw [integral_add (hi hf) (hi hk), add_div]
  · rw [integral_const_mul, mul_div_assoc]
  · rw [integral_mul_left_eq_self]

noncomputable def ofCompactGroup : InvariantRUCMean G :=
  ofHaar (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G))

end Bost.Analytic.InvariantRUCMean
