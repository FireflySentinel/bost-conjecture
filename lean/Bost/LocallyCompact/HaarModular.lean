module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section

noncomputable section
open scoped Pointwise NNReal ENNReal
open Filter Set MeasureTheory MeasureTheory.Measure Topology

namespace Bost.LocallyCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem continuous_integral_comp_mulRight (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {f : G → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) :
    Continuous fun g => ∫ x, f (x * g) ∂μ := by
  apply continuous_iff_continuousAt.mpr
  intro g
  obtain ⟨K, hK, hgK⟩ := exists_compact_mem_nhds g
  let D := tsupport f * K⁻¹
  have hD : IsCompact D := hk.mul hK.inv
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuous hf
  apply continuousAt_of_dominated (bound := D.indicator fun _ => max 0 C)
  · exact Eventually.of_forall fun h => (hf.comp (continuous_mul_const h)).aestronglyMeasurable
  · filter_upwards [hgK] with h hh
    apply ae_of_all
    intro x
    by_cases hx : x ∈ D
    · simp only [Set.indicator_of_mem hx]
      exact (hC (x * h)).trans (le_max_right _ _)
    · rw [Set.indicator_of_notMem hx]
      have he : x * h ∉ Function.support f := by
        intro hs
        apply hx
        exact ⟨x * h, subset_closure hs, h⁻¹, Set.inv_mem_inv.mpr hh, mul_inv_cancel_right x h⟩
      rw [Function.notMem_support.mp he, norm_zero]
  · exact (integrableOn_const (C := max 0 C) (hD.measure_lt_top (μ := μ)).ne).integrable_indicator
      hD.isClosed.measurableSet
  · exact ae_of_all _ fun x => (hf.comp (continuous_const_mul x)).continuousAt

theorem continuous_modularCharacter (μ : Measure G) [IsHaarMeasure μ] :
    Continuous (modularCharacter (G := G)) := by
  obtain ⟨⟨f,hf⟩, hk, hn, h1⟩ : ∃ F : C(G, ℝ),
      HasCompactSupport F ∧ 0 ≤ F ∧ F 1 ≠ 0 := exists_continuous_nonneg_pos 1
  have hfin : (∫ x, f x ∂μ) ≠ 0 :=
    (hf.integral_pos_of_hasCompactSupport_nonneg_nonzero hk hn h1).ne'
  have he (g : G) : (modularCharacter g : ℝ) = (∫ x, f (x * g) ∂μ) / ∫ x, f x ∂μ := by
    change (modularCharacterFun g : ℝ) = _
    rw [modularCharacterFun_eq_haarScalarFactor μ,
      haarScalarFactor_eq_integral_div _ _ hf hk hfin,
      integral_map (measurable_mul_const g).aemeasurable hf.aestronglyMeasurable]
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  exact ((continuous_integral_comp_mulRight μ hf hk).div_const _).congr (fun g => (he g).symm)

end Bost.LocallyCompact
