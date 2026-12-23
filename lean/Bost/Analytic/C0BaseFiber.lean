module

public import Bost.Analytic.C0OpenClosed
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Analytic

variable {X A : Type*} [TopologicalSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A]

def evalC0 (x : X) : C₀(X, A) →L[ℝ] A :=
  (show C₀(X, A) →ₗ[ℝ] A from
    { toFun := fun f => f x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }).mkContinuous 1 fun f => by
    rw [one_mul]
    exact f.toBCF.norm_coe_le_norm x

@[simp] theorem evalC0_apply (x : X) (f : C₀(X, A)) : evalC0 x f = f x := rfl

def compactScalarAction (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (f : C(X, A)) : C₀(X, A) where
  toFun x := φ x • f x
  continuous_toFun := φ.continuous.smul f.continuous
  zero_at_infty' := (hφ.smul_right (f' := (f : X → A))).is_zero_at_infty

@[simp] theorem compactScalarAction_apply (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (f : C(X, A)) (x : X) :
    compactScalarAction φ hφ f x = φ x • f x := rfl

variable [T2Space X] [LocallyCompactSpace X]

theorem evalC0_surjective (x : X) : Function.Surjective (evalC0 (A := A) x) := by
  intro a
  obtain ⟨φ, hφ₁, _, hφ, _⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) isClosed_empty (disjoint_empty _)
  refine ⟨compactScalarAction φ hφ (ContinuousMap.const X a), ?_⟩
  change φ x • a = a
  rw [show φ x = 1 from hφ₁ rfl, one_smul]

theorem closure_compactScalarAction_vanishingAt (x : X) :
    closure {g : C₀(X, A) | ∃ (φ : C(X, ℝ)) (hφ : HasCompactSupport φ), φ x = 0 ∧
      ∃ f : C₀(X, A), g = compactScalarAction φ hφ f.toContinuousMap} =
      {f : C₀(X, A) | f x = 0} := by
  refine le_antisymm (closure_minimal ?_ (isClosed_eq (evalC0 (A := A) x).continuous continuous_const)) ?_
  · rintro g ⟨φ, hφ, hφx, f, rfl⟩
    simp [hφx]
  · intro f hf
    change f x = 0 at hf
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    let K := {y | ε / 2 ≤ ‖f y‖}
    have hK : IsCompact K := isCompact_c0_superlevel f (half_pos hε)
    have hd : Disjoint K {x} := by
      apply disjoint_singleton_right.mpr
      intro h
      change ε / 2 ≤ ‖f x‖ at h
      rw [hf, norm_zero] at h
      exact (not_le_of_gt (half_pos hε)) h
    obtain ⟨φ, hφK, hφx, hφ, hφI⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_singleton hd
    let g := compactScalarAction φ hφ f.toContinuousMap
    refine ⟨g, ⟨φ, hφ, hφx rfl, f, rfl⟩, ?_⟩
    have hb : ‖(f - g).toBCF‖ ≤ ε / 2 := by
      apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
      intro y
      change ‖f y - φ y • f y‖ ≤ ε / 2
      by_cases hy : y ∈ K
      · rw [show φ y = 1 from hφK hy, one_smul, sub_self, norm_zero]
        exact (half_pos hε).le
      · have hcoef : 0 ≤ 1 - φ y := sub_nonneg.mpr (hφI y).2
        have hz : f y - φ y • f y = (1 - φ y) • f y := by rw [sub_smul, one_smul]
        rw [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hφI y).1)).trans (le_of_lt (lt_of_not_ge hy))
    rw [dist_eq_norm]
    exact hb.trans_lt (half_lt_self hε)

end Bost.Analytic
