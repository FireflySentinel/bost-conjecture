module

public import Bost.Amenable.HigsonKasparovExcitedScale

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap InnerProductSpace Metric
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace unitInterval

namespace Bost.Amenable.HigsonKasparov

open FockSpace ContinuousField

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H)

theorem compact_fieldHom_perturb {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {D : Submodule ℝ K} {k : D →ₗ[ℝ] K} (E : Diagonalization D k ι) (he : ∀ i, 0 ≤ E.weight i)
    (ht : Tendsto E.weight cofinite atTop) {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (g : C₀(ℝ, ℂ))
    (x : ℝ) : IsCompactOperator ((E.perturb r α).oddTransform.fieldHom g x) := by
  have hw (i) : (E.perturb r α).weight i = r * (1 + α * E.weight i) := rfl
  have h₀ (i) : 0 < (E.perturb r α).weight i := by
    rw [hw]
    have := he i
    positivity
  have hroot : IsCompactOperator (E.perturb r α).oddTransform.root := by
    refine (E.perturb r α).compact_root (fun i => (h₀ i).ne') fun R => ?_
    have h₁ : Tendsto (E.perturb r α).weight cofinite atTop := by
      rw [show (E.perturb r α).weight = fun i => r * (1 + α * E.weight i) from funext hw]
      exact Tendsto.const_mul_atTop hr
        (tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop hα ht))
    have h₂ := h₁.eventually (eventually_gt_atTop (Real.sqrt |R|))
    rw [eventually_cofinite] at h₂
    refine h₂.subset fun i hi => not_lt.mpr ?_
    rw [← Real.sqrt_sq (h₀ i).le]
    exact Real.sqrt_le_sqrt (le_trans hi (le_abs_self R))
  exact OddTransform.compact_fieldHom (E.perturb r α).oddTransform x hroot g

omit [TopologicalSpace.SeparableSpace H] in
theorem compact_excitedPoint (l : I) (s : OpenTime) (g : C₀(ℝ, ℂ)) (x : ℝ) :
    IsCompactOperator (excitedPoint h l s g x) := by
  by_cases hl : 0 < (l : ℝ)
  swap
  · rw [excitedPoint_of_not_pos h hl]
    exact isCompactOperator_zero
  rw [excitedPoint_of_pos h hl]
  exact (compact_fieldHom_perturb (normalWeight h (affineOriginStage H))
    (normalWeight_nonneg h _) (h.compress (affineOriginStage H).val.direction).tendsto_energy
    (div_pos (Real.sqrt_pos.mpr s.property.1) hl) s.property.1 g x).comp_clm _

end Bost.Amenable.HigsonKasparov
