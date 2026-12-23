module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public noncomputable section

namespace Bost.LocallyCompact

open Convexity

def probabilityWeights (J : Type*) [Fintype J] : Set (J → ℝ) :=
  {p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}

theorem compact_probabilityWeights (J : Type*) [Fintype J] : IsCompact (probabilityWeights J) := by
  have hr : probabilityWeights J = Set.range (fun w : StdSimplex ℝ J => (w.weights : J → ℝ)) := by
    rw [StdSimplex.range_toFun_comp_weights]
    ext p
    simp [probabilityWeights]
  rw [hr]
  exact isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ J).continuous

theorem convex_probabilityWeights (J : Type*) [Fintype J] : Convex ℝ (probabilityWeights J) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hp.1 j)) (mul_nonneg hb (hq.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, smul_eq_mul, mul_one, hab]

theorem single_probabilityWeights {J : Type*} [Fintype J] [DecidableEq J] (i : J) :
    Pi.single i 1 ∈ probabilityWeights J := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases h : j = i <;> simp [h]

end Bost.LocallyCompact
