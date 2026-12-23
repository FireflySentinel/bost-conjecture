module

public import Bost.TopSide.Cutoff

@[expose] public section

noncomputable section
open scoped Pointwise ZeroAtInfty NNReal
open Filter Set MeasureTheory MeasureTheory.Measure Topology

namespace Bost.TopSide

variable {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace Y] [T2Space Y]
  [MulAction G Y] [ProperSMul G Y]
variable (μ : Measure G) [IsHaarMeasure μ] {f : C(Y, ℝ)}

def orbitMass (f : C(Y, ℝ)) (y : Y) : ℝ := ∫ g : G, f (g⁻¹ • y) ∂μ

omit [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [T2Space Y] [ProperSMul G Y] in
theorem orbitMass_smul (f : C(Y, ℝ)) (g : G) (y : Y) :
    orbitMass μ f (g • y) = orbitMass μ f y := by
  rw [orbitMass, ← integral_mul_left_eq_self (fun h : G => f (h⁻¹ • (g • y))) g]
  simp only [mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel, mul_one, orbitMass]

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space Y] in
theorem continuous_orbitMass [LocallyCompactSpace Y] [FirstCountableTopology Y] (hf : HasCompactSupport f) :
    Continuous (orbitMass μ f) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨K, hK, hyK⟩ := exists_compact_mem_nhds y
  let D := {g : G | (g • tsupport f ∩ K).Nonempty}
  have hD : IsCompact D := ProperSMul.isCompact_setOfPred_inter_nonempty hf hK
  obtain ⟨C,hC⟩ := hf.exists_bound_of_continuous f.continuous
  apply continuousAt_of_dominated (bound := D.indicator fun _ => max 0 C)
  · exact Eventually.of_forall fun z =>
      (f.continuous.comp (continuous_inv.smul continuous_const)).aestronglyMeasurable
  · filter_upwards [hyK] with z hz
    apply ae_of_all
    intro g
    by_cases hg : g ∈ D
    · rw [Set.indicator_of_mem hg]
      exact (hC _).trans (le_max_right _ _)
    · rw [Set.indicator_of_notMem hg]
      have hz0 : g⁻¹ • z ∉ tsupport f := by
        intro h
        exact hg ⟨z, ⟨g⁻¹ • z,h,smul_inv_smul g z⟩, hz⟩
      rw [image_eq_zero_of_notMem_tsupport hz0, norm_zero]
  · exact (integrableOn_const (C := max 0 C) (hD.measure_lt_top (μ := μ)).ne).integrable_indicator
      hD.isClosed.measurableSet
  · exact ae_of_all _ fun g => (f.continuous.comp (continuous_const_smul g⁻¹)).continuousAt

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem exists_cutoff_of_isCompact [LocallyCompactSpace Y] [FirstCountableTopology Y] {K : Set Y} (hK : IsCompact K)
    (hcover : ∀ y : Y, ∃ g : G, g⁻¹ • y ∈ K) : Nonempty (Cutoff μ Y) := by
  obtain ⟨f,hfK,_,hf,hfI⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  have hf0 : ∀ y, 0 ≤ f y := fun y => (hfI y).1
  have hmass (y : Y) : 0 < orbitMass μ f y := by
    obtain ⟨g,hg⟩ := hcover y
    exact (f.continuous.comp (continuous_inv.smul continuous_const)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hasCompactSupport_orbit hf y) (fun h => hf0 (h⁻¹ • y)) (by
        change f (g⁻¹ • y) ≠ 0
        rw [hfK hg]
        exact one_ne_zero)
  let c : C(Y, ℝ) :=
    ⟨fun y => f y / orbitMass μ f y,
      f.continuous.div (continuous_orbitMass μ hf) (fun y => (hmass y).ne')⟩
  have hc : HasCompactSupport c := by
    apply hf.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro y hy
    by_contra hi
    exact hy (by simp [c, image_eq_zero_of_notMem_tsupport hi])
  refine ⟨⟨c, hc, fun y => div_nonneg (hf0 y) (hmass y).le, ?_⟩⟩
  intro y
  change (∫ g, f (g⁻¹ • y) / orbitMass μ f (g⁻¹ • y) ∂μ) = 1
  simp_rw [orbitMass_smul]
  rw [integral_div]
  exact div_self (hmass y).ne'

end Bost.TopSide
