module

public import Bost.LocallyCompact.CompactMultiplierContinuity

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open Bost.Analytic

namespace Bost.Analytic.HilbertModule

variable {B Z : Type*} [NonUnitalCStarAlgebra B] [TopologicalSpace Z] (M : HilbertModule ℂ B)


theorem continuous_compact_field_mul_left (U : Z → M.adjointable) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ t, ‖U t‖ ≤ C) (hstrong : ∀ x, Continuous fun t => (U t).val x)
    (k : Z → M.V →L[ℂ] M.V) (hk : ∀ t, k t ∈ M.compactOperators) (hkc : Continuous k) :
    Continuous fun t => (U t).val*k t := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have h1 : ∀ᶠ t in 𝓝 t₀, dist (k t) (k t₀) < ε/(2*(C+1)) :=
    Metric.continuousAt_iff'.mp hkc.continuousAt _ (by positivity)
  have h2 : ∀ᶠ t in 𝓝 t₀, dist ((U t).val*k t₀) ((U t₀).val*k t₀) < ε/2 :=
    Metric.continuousAt_iff'.mp (M.continuous_compact_mul_left U hC hU hstrong (hk t₀)).continuousAt (ε/2) (half_pos hε)
  filter_upwards [h1,h2] with t ht ht'
  have h : dist ((U t).val*k t) ((U t).val*k t₀) ≤ C*dist (k t) (k t₀) := by
    rw [dist_eq_norm,dist_eq_norm,← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hU t) (norm_nonneg _))
  have hh : C*dist (k t) (k t₀) < ε/2 := by
    calc
      _ ≤ (C+1)*dist (k t) (k t₀) := by gcongr; linarith
      _ < (C+1)*(ε/(2*(C+1))) := mul_lt_mul_of_pos_left ht (by positivity)
      _ = ε/2 := by field_simp
  exact (dist_triangle _ ((U t).val*k t₀) _).trans_lt ((add_lt_add (h.trans_lt hh) ht').trans_eq (by ring))

end Bost.Analytic.HilbertModule
