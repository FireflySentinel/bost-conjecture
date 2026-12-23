module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.Criterion.Gamma

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem adjoint_compLp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) : adjoint (T.compLpL 2 μ) = (adjoint T).compLpL 2 μ := by
  refine Eq.symm ((eq_adjoint_iff _ _).mpr fun x y => ?_)
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(adjoint T).coeFn_compLpL (p := 2) (μ := μ) x,
    T.coeFn_compLpL (p := 2) (μ := μ) y] with t h₁ h₂
  rw [h₁, h₂, adjoint_inner_left]

end Bost.Criterion.Gamma
