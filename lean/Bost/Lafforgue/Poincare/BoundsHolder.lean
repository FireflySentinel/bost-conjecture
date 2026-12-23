module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

theorem sch_lintegral_holder {α : Type*} [MeasurableSpace α] (μ : Measure α) {a H : α → ℝ≥0∞}
    (ha : AEMeasurable a μ) (hH : AEMeasurable H μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, a x * H x ∂μ) ^ p ≤ (∫⁻ x, a x ∂μ) ^ (p - 1) * ∫⁻ x, a x * H x ^ p ∂μ := by
  rcases eq_or_lt_of_le hp with hp1 | hp1
  · subst hp1
    simp
  set q : ℝ := p / (p - 1) with hqdef
  have hpq : p.HolderConjugate q := .conjExponent hp1
  have hq0 : 0 < q := hpq.symm.pos
  have hp0 : 0 < p := hpq.pos
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm (f := fun x => a x ^ (1 / q))
    (g := fun x => a x ^ (1 / p) * H x) (ha.pow_const _) ((ha.pow_const _).mul hH)
  have e1 : ∀ x, ((fun x => a x ^ (1 / q)) * fun x => a x ^ (1 / p) * H x) x = a x * H x := by
    intro x
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    rw [show 1 / q + 1 / p = 1 by rw [add_comm]; simpa using hpq.one_div_add_one_div,
      ENNReal.rpow_one]
  have e2 : ∀ x, (a x ^ (1 / q)) ^ q = a x := by
    intro x
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have e3 : ∀ x, (a x ^ (1 / p) * H x) ^ p = a x * H x ^ p := by
    intro x
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  simp only [e1, e2, e3] at h
  have h2 := ENNReal.rpow_le_rpow h hp0.le
  refine h2.trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  congr 2
  rw [hqdef]
  field_simp [(sub_pos.2 hp1).ne']

theorem sch_rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ≥0∞) ^ (p - 1) * ∑ i ∈ s, f i ^ p :=
  ENNReal.rpow_sum_le_const_mul_sum_rpow s f hp

theorem sch_rpow_sub_one_mul_le {A B : ℝ≥0∞} (hA : 1 ≤ A) (hB : 1 ≤ B) {p : ℝ} (hp : 1 ≤ p) :
    A ^ (p - 1) * B ≤ (A * B) ^ p := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  refine mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le hA (by linarith)) ?_
  calc B = B ^ (1 : ℝ) := (ENNReal.rpow_one B).symm
    _ ≤ B ^ p := ENNReal.rpow_le_rpow_of_exponent_le hB hp

end Bost.Lafforgue
