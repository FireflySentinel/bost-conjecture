module

public import Bost.Criterion.Gamma.CutoffIsometry
public import Bost.Analytic.CutoffProjection

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Bost.TopSide
open scoped ZeroAtInfty CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic LocallyCompact

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

omit [SecondCountableTopology G] [T2Space G] [BorelSpace G] [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem action_cutoffCoefficient {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G Y]
    (c : Cutoff μ Y) (x g : G) :
    zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ) x⁻¹ (c.coefficient ℂ (-1/2) g) =
      (modularWeight g : ℂ) • (cutoffRootAt c x * cutoffRootAt c (g⁻¹ * x)) := by
  refine ZeroAtInftyContinuousMap.ext fun y => ?_
  change c.coefficient ℂ (-1/2) g (x⁻¹⁻¹ • y) =
    (modularWeight g : ℂ) * (cutoffRootAt c x * cutoffRootAt c (g⁻¹ * x)) y
  rw [inv_inv, Cutoff.coefficient_apply, cutoffRootAt_mul_apply, mul_smul]
  change ((modularPower (-1/2) g * Real.sqrt (c.function (x • y) *
    c.function (g⁻¹ • x • y)) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, Real.sqrt_mul (c.nonneg _), Complex.ofReal_mul]
  rfl

end Bost.Criterion.Gamma
