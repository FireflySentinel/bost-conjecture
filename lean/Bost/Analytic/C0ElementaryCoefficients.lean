module

public import Bost.Analytic.CompactSetVectorApproximation

@[expose] public section

noncomputable section
open Set
open scoped ZeroAtInfty

namespace Bost.Analytic

variable {X V : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

private def cutoffOnC0 (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) : C₀(X, V) →ₗ[ℝ] C₀(X, V) where
  toFun f := compactScalarAction φ hφ f.toContinuousMap
  map_add' f g := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    exact smul_add (φ x) (f x) (g x)
  map_smul' r f := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    exact smul_comm (φ x) r (f x)

omit [T2Space X] [LocallyCompactSpace X] in
private theorem cutoffOnC0_mem_span (φ : C(X, ℝ)) (hφ : HasCompactSupport φ)
    {f : C₀(X, V)} (hf : f ∈ Submodule.span ℝ elementaryCoefficientSections) :
    cutoffOnC0 φ hφ f ∈ Submodule.span ℝ elementaryCoefficientSections := by
  let W : Submodule ℝ C₀(X, V) := Submodule.span ℝ elementaryCoefficientSections
  have h : W ≤ W.comap (cutoffOnC0 φ hφ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ψ, hψ, v, rfl⟩
    apply Submodule.subset_span
    refine ⟨φ * ψ, hφ.mul_right, v, ?_⟩
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change φ x • (ψ x • v) = (φ x * ψ x) • v
    exact (mul_smul (φ x) (ψ x) v).symm
  exact h hf

theorem dense_elementaryCoefficientSpan :
    Dense (Submodule.span ℝ (elementaryCoefficientSections : Set C₀(X, V)) : Set C₀(X, V)) := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  let S := {x | η ≤ ‖f x‖}
  have hS : IsCompact S := isCompact_c0_superlevel f hη
  let fS : C(S, V) := f.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨F, hF, _, hclose⟩ := exists_c0_approxExtension_mem_span hS fS
    (norm_nonneg f) (fun x => f.toBCF.norm_coe_le_norm x) hη
  let O : Set X := {x | ‖F x - f x‖ < 2 * η}
  have hO : IsOpen O := isOpen_lt (F.continuous.sub f.continuous).norm continuous_const
  have hSO : S ⊆ O := fun x hx => (hclose ⟨x, hx⟩).trans_lt (by linarith)
  obtain ⟨φ, hφS, hφOut, hφ, hφI⟩ :=
    exists_continuous_one_zero_of_isCompact hS hO.isClosed_compl (disjoint_compl_right_iff_subset.mpr hSO)
  let F' := cutoffOnC0 φ hφ F
  refine ⟨F', cutoffOnC0_mem_span φ hφ hF, ?_⟩
  have hnorm : ‖F' - f‖ ≤ 3 * η := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    by_cases hx : x ∈ S
    · change ‖φ x • F x - f x‖ ≤ _
      rw [show φ x = (1 : ℝ) from hφS hx, one_smul]
      exact (hclose ⟨x, hx⟩).trans (by linarith)
    · have hfx : ‖f x‖ ≤ η := le_of_lt (lt_of_not_ge hx)
      by_cases ho : x ∈ O
      · change ‖φ x • F x - f x‖ ≤ _
        calc
          _ = ‖φ x • (F x - f x) + (φ x - 1) • f x‖ := by
            congr 1
            rw [smul_sub, sub_smul, one_smul]
            abel
          _ ≤ ‖φ x • (F x - f x)‖ + ‖(φ x - 1) • f x‖ := norm_add_le _ _
          _ = φ x * ‖F x - f x‖ + (1 - φ x) * ‖f x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (hφI x).1, abs_of_nonpos (sub_nonpos.mpr (hφI x).2), neg_sub]
          _ ≤ 2 * η + η := add_le_add
            ((mul_le_of_le_one_left (norm_nonneg _) (hφI x).2).trans (show ‖F x - f x‖ < 2 * η from ho).le)
            ((mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hφI x).1)).trans hfx)
          _ = 3 * η := by ring
      · change ‖φ x • F x - f x‖ ≤ _
        rw [show φ x = (0 : ℝ) from hφOut ho, zero_smul, zero_sub, norm_neg]
        exact hfx.trans (by linarith)
  rw [dist_eq_norm, norm_sub_rev]
  have hlt : 3 * η < ε := by dsimp [η]; linarith
  exact hnorm.trans_lt hlt

end Bost.Analytic
