module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section
open Set Metric

namespace Bost.LocallyCompact

variable {X : Type*} [PseudoMetricSpace X]

def centreWindow (r : ℝ) (x y : X) : ℝ := min 1 (max 0 (2 - dist x y / r))

theorem centreWindow_nonneg (r : ℝ) (x y : X) : 0 ≤ centreWindow r x y :=
  le_min zero_le_one (le_max_left _ _)

theorem centreWindow_le_one (r : ℝ) (x y : X) : centreWindow r x y ≤ 1 := min_le_left _ _

theorem centreWindow_zero {r : ℝ} (hr : 0 < r) {x y : X} (h : 2*r ≤ dist x y) : centreWindow r x y = 0 := by
  unfold centreWindow
  rw [max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hr).mpr h)), min_eq_right zero_le_one]

def centreScore (r : ℝ) (P : X →₀ ℝ) (y : X) : ℝ := P.sum fun x p => p * centreWindow r x y

def cosetScoreMaximum (r : ℝ) (P : X →₀ ℝ) : ℝ := sSup (range (centreScore r P))

def scoreExcess (r : ℝ) (P : X →₀ ℝ) : ℝ := max 0 (cosetScoreMaximum r P - 0.80)

theorem centreScore_eq_zero_of_far {r : ℝ} (hr : 0 < r) (P : X →₀ ℝ) (y : X)
    (h : ∀ x ∈ P.support, 2*r ≤ dist x y) : centreScore r P y = 0 := by
  unfold centreScore Finsupp.sum
  exact Finset.sum_eq_zero fun x hx => by
    change P x * centreWindow r x y = 0
    rw [centreWindow_zero hr (h x hx), mul_zero]

theorem centreScore_finite_support {r : ℝ} (hr : 0 < r) (U : Finset X)
    (hfinite : ∀ x : X, (ball x (2*r)).Finite) :
    ∃ S : Finset X, ∀ P : X →₀ ℝ, P.support ⊆ U → ∀ y ∉ S, centreScore r P y = 0 := by
  classical
  let S := U.biUnion fun x => (hfinite x).toFinset
  refine ⟨S, fun P hP y hy => centreScore_eq_zero_of_far hr P y fun x hx => ?_⟩
  by_contra! h
  exact hy (Finset.mem_biUnion.mpr ⟨x, hP hx, (hfinite x).mem_toFinset.mpr (by simpa [dist_comm] using h)⟩)

def GrowthBound (X : Type*) [PseudoMetricSpace X] (C₀ : ℝ) : Prop :=
  ∀ x : X, ∀ R : ℝ, 1 ≤ R → (closedBall x R).Finite ∧ Real.log (closedBall x R).ncard ≤ C₀ * R

theorem GrowthBound.ball_finite {C₀ : ℝ} (hX : GrowthBound X C₀) {R : ℝ} (hR : 1 ≤ R) (z : X) :
    (ball z R).Finite :=
  (hX z R hR).1.subset ball_subset_closedBall

theorem GrowthBound.ncard_ball_le {C₀ : ℝ} (hX : GrowthBound X C₀) {R : ℝ} (hR : 1 ≤ R) (z : X) :
    ((ball z R).ncard : ℝ) ≤ Real.exp (|C₀| * R) := by
  obtain ⟨hf,hl⟩ := hX z R hR
  have hle : (ball z R).ncard ≤ (closedBall z R).ncard := Set.ncard_le_ncard ball_subset_closedBall hf
  have hpos : 0 < (closedBall z R).ncard :=
    (Set.ncard_pos hf).mpr ⟨z,mem_closedBall_self (by linarith)⟩
  have h₁ : ((closedBall z R).ncard : ℝ) ≤ Real.exp (C₀ * R) :=
    (Real.log_le_iff_le_exp (by exact_mod_cast hpos)).mp hl
  have h₂ : Real.exp (C₀ * R) ≤ Real.exp (|C₀| * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by linarith))
  exact (Nat.cast_le.mpr hle).trans (h₁.trans h₂)

theorem GrowthBound.countable {C₀ : ℝ} (hX : GrowthBound X C₀) : Countable X := by
  rcases isEmpty_or_nonempty X with hX₀|⟨⟨x⟩⟩
  · infer_instance
  · have hU : (⋃ n : ℕ, closedBall x ((n:ℝ)+1)) = univ := by
      refine eq_univ_of_forall fun y => mem_iUnion.mpr ?_
      obtain ⟨n,hn⟩ := exists_nat_ge (dist y x)
      exact ⟨n,mem_closedBall.mpr (by linarith)⟩
    have hc : (univ : Set X).Countable := by
      rw [← hU]
      exact countable_iUnion fun n => (hX x _ (by linarith [Nat.cast_nonneg (α := ℝ) n])).1.countable
    exact countable_univ_iff.mp hc

end Bost.LocallyCompact
