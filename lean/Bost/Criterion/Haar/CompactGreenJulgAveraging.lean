module

public import Bost.Criterion.Haar.CompactGreenJulgCutoffAction
public import Bost.LocallyCompact.KasparovSmoothedHomotopy

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact MeasureTheory MeasureTheory.Measure Filter Set

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B]
  {β : IsometricAction ℂ G B}
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

def greenAverageWeight : Lp ℝ 1 μ :=
  (memLp_const (μ := μ) (1:ℝ)).toLp (fun _ : G => 1)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem greenAverageWeight_ae : (greenAverageWeight μ : G → ℝ) =ᵐ[μ] (fun _ => 1) :=
  (memLp_const (μ := μ) (1:ℝ)).coeFn_toLp

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem greenAverageWeight_integral : (∫ g, greenAverageWeight μ g ∂μ) = 1 := by
  rw [integral_congr_ae (greenAverageWeight_ae μ)]
  simp

variable (c : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β)
  [c.E.StronglyContinuous]

local instance greenAverageReal : NormedSpace ℝ c.E.hilbert.V :=
  NormedSpace.restrictScalars ℝ ℂ c.E.hilbert.V
local instance greenAverageTower : IsScalarTower ℝ ℂ c.E.hilbert.V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

def greenAveragedCycle := c.haarSmoothedCycle μ (greenAverageWeight μ) (greenAverageWeight_integral μ)

omit [T2Space G] in
theorem greenAveragedCycle_fixed (h : G) :
    (greenAveragedCycle μ c).E.translate h (greenAveragedCycle μ c).operator = (greenAveragedCycle μ c).operator := by
  apply Subtype.ext
  let w := greenAverageWeight μ
  let E := c.E
  let F := c.operator.val
  change E.translateMap h (E.averageOperatorL1 μ F w) = E.averageOperatorL1 μ F w
  rw [EquivariantHilbertModule.averageOperatorL1,E.translate_averageOperator]
  apply E.averageOperator_weight_congr
  have he := (greenAverageWeight_ae μ).comp_tendsto ((measurePreserving_mul_left μ h⁻¹).quasiMeasurePreserving.tendsto_ae)
  exact he.trans (greenAverageWeight_ae μ).symm

omit [T2Space G] in
theorem greenAveragedCycle_star (hc : star c.operator = c.operator) :
    let F : c.E.hilbert.adjointable := (greenAveragedCycle μ c).operator
    star F = F := by
  apply Subtype.ext
  change (star (c.E.averageAdjointableL1 μ c.operator (greenAverageWeight μ))).val =
    (c.E.averageAdjointableL1 μ c.operator (greenAverageWeight μ)).val
  have h := c.E.averageOperatorL1_isAdjoint μ c.operator (greenAverageWeight μ)
  rw [hc] at h
  exact (c.E.hilbert.isAdjoint_star _).unique h

end Bost.Criterion.Haar
