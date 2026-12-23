module

public import Bost.LocallyCompact.HaarRegularCompactColumns
public import Bost.LocallyCompact.IntegratedAdjoint

@[expose] public section

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Pointwise InnerProductSpace ENNReal

namespace Bost.LocallyCompact

variable {𝕜 G H : Type*} [RCLike 𝕜] [MeasurableSpace G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

def haarRegularLpColumn (μ : Measure G) (T : Lp (H →L[𝕜] H) 2 μ) :
    H →L[𝕜] HaarL2 (H := H) μ :=
  ((ContinuousLinearMap.apply 𝕜 H : H →L[𝕜] (H →L[𝕜] H) →L[𝕜] H).compLpL₂ 2 μ).flip T

theorem haarRegularLpColumn_ae (μ : Measure G) (T : Lp (H →L[𝕜] H) 2 μ) (w : H) :
    (haarRegularLpColumn μ T w : G → H) =ᵐ[μ] fun g => T g w :=
  (ContinuousLinearMap.apply 𝕜 H w).coeFn_compLp T

theorem norm_haarRegularLpColumn_le (μ : Measure G) (T : Lp (H →L[𝕜] H) 2 μ) :
    ‖haarRegularLpColumn μ T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro w
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [haarRegularLpColumn_ae μ T w] with g hg
  rw [hg, mul_comm]
  exact (T g).le_opNorm w

variable [TopologicalSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

def haarRegularSupportedColumn (T : C(G, H →L[𝕜] H)) (hT : HasCompactSupport T) :
    H →L[𝕜] HaarL2 (H := H) μ :=
  let h := T.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) hT
  haarRegularLpColumn μ (h.toLp T)

theorem haarRegularSupportedColumn_ae (T : C(G, H →L[𝕜] H)) (hT : HasCompactSupport T) (w : H) :
    (haarRegularSupportedColumn μ T hT w : G → H) =ᵐ[μ] fun g => T g w :=
  let h := T.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) hT
  (haarRegularLpColumn_ae μ (h.toLp T) w).trans ((h.coeFn_toLp).fun_comp (ContinuousLinearMap.apply 𝕜 H w))

theorem norm_haarRegularSupportedColumn_le (T : C(G, H →L[𝕜] H)) (hT : HasCompactSupport T)
    {S : Set G} (hS : IsCompact S) (hSm : MeasurableSet S)
    (hSupp : Function.support T ⊆ S) {C : ℝ} (_ : 0 ≤ C) (hb : ∀ g, ‖T g‖ ≤ C) :
    ‖haarRegularSupportedColumn μ T hT‖ ≤ C * (μ.real S) ^ (1 / 2 : ℝ) := by
  let h := T.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) hT
  let oneS : Lp ℝ 2 μ := indicatorConstLp 2 hSm (hS.measure_lt_top (μ := μ)).ne (1 : ℝ)
  refine (norm_haarRegularLpColumn_le μ (h.toLp T)).trans ?_
  have hnorm : ‖oneS‖ = (μ.real S) ^ (1 / 2 : ℝ) := by
    change ‖indicatorConstLp 2 hSm (hS.measure_lt_top (μ := μ)).ne (1 : ℝ)‖ = _
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Measure.real, ENNReal.toReal_rpow]
  rw [← hnorm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hOne : (oneS : G → ℝ) =ᵐ[μ] S.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  filter_upwards [h.coeFn_toLp, hOne] with g hg hg'
  rw [hg, hg']
  by_cases hgS : g ∈ S
  · simpa only [indicator_of_mem hgS, norm_one, mul_one] using hb g
  · simp only [Function.notMem_support.mp (fun hs => hgS (hSupp hs)), indicator_of_notMem hgS,
      norm_zero, mul_zero, le_rfl]

end Bost.LocallyCompact
