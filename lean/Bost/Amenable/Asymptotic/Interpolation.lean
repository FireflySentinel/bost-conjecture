module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Asymptotic

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

def interpolate (a : ℕ → V) (t : ℝ) : V :=
  (1 - (t - 1 - ⌊t - 1⌋₊)) • a ⌊t - 1⌋₊ + (t - 1 - ⌊t - 1⌋₊) • a (⌊t - 1⌋₊ + 1)

theorem interpolate_mem {s : Set V} (hs : Convex ℝ s) (a : ℕ → V) {t : ℝ} (ht : 1 ≤ t)
    (h : a ⌊t - 1⌋₊ ∈ s) (h' : a (⌊t - 1⌋₊ + 1) ∈ s) : interpolate a t ∈ s := by
  have h0 : (⌊t - 1⌋₊ : ℝ) ≤ t - 1 := Nat.floor_le (by linarith)
  have h1 : t - 1 < (⌊t - 1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  exact hs h h' (by linarith) (by linarith) (by ring)

theorem linearMap_interpolate (T : V →ₗ[ℝ] W) (a : ℕ → V) (t : ℝ) :
    T (interpolate a t) = interpolate (fun n => T (a n)) t := by
  simp only [interpolate, map_add, map_smul]

theorem interpolate_eq_sum (a : ℕ → V) {t : ℝ} (ht : 1 ≤ t) {N : ℕ} (hN : t - 1 < N) :
    interpolate a t = a 0 + ∑ k ∈ Finset.range N, max 0 (min 1 (t - 1 - k)) • (a (k + 1) - a k) := by
  have h0 : (⌊t - 1⌋₊ : ℝ) ≤ t - 1 := Nat.floor_le (by linarith)
  have h1 : t - 1 < (⌊t - 1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnN : ⌊t - 1⌋₊ + 1 ≤ N := (Nat.floor_lt (by linarith)).mpr hN
  have hlow : ∑ k ∈ Finset.range ⌊t - 1⌋₊, max 0 (min 1 (t - 1 - k)) • (a (k + 1) - a k) =
      a ⌊t - 1⌋₊ - a 0 := by
    rw [← Finset.sum_range_sub a]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : (k : ℝ) + 1 ≤ ⌊t - 1⌋₊ := by exact_mod_cast Finset.mem_range.mp hk
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]
  have hhigh : ∑ k ∈ Finset.range (⌊t - 1⌋₊ + 1), max 0 (min 1 (t - 1 - k)) • (a (k + 1) - a k) =
      ∑ k ∈ Finset.range N, max 0 (min 1 (t - 1 - k)) • (a (k + 1) - a k) := by
    refine Finset.sum_subset (Finset.range_mono hnN) fun k _ hk => ?_
    have hk' : (⌊t - 1⌋₊ : ℝ) + 1 ≤ k := by
      exact_mod_cast not_lt.mp (fun h => hk (Finset.mem_range.mpr h))
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_smul]
  rw [← hhigh, Finset.sum_range_succ, hlow, min_eq_right (by linarith),
    max_eq_right (by linarith), interpolate, sub_smul, one_smul, smul_sub]
  abel

theorem continuousOn_interpolate (a : ℕ → V) : ContinuousOn (interpolate a) (Ici 1) := by
  intro t ht
  obtain ⟨N, hN⟩ := exists_nat_gt (t - 1)
  have hc : Continuous fun t : ℝ =>
      a 0 + ∑ k ∈ Finset.range N, max 0 (min 1 (t - 1 - k)) • (a (k + 1) - a k) := by
    fun_prop
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (interpolate_eq_sum a ht hN)
  have h : ∀ᶠ s in 𝓝[Ici 1] t, s - 1 < (N : ℝ) :=
    nhdsWithin_le_nhds ((continuous_id.sub continuous_const).continuousAt.eventually_lt
      continuousAt_const hN)
  filter_upwards [h, self_mem_nhdsWithin] with s hs hs1
  exact interpolate_eq_sum a hs1 hs

theorem continuous_interpolate (a : ℕ → V) :
    Continuous fun t : Ici (1 : ℝ) => interpolate a t :=
  (continuousOn_interpolate a).domRestrict

theorem tendsto_floor_sub_one :
    Tendsto (fun t : Ici (1 : ℝ) => ⌊(t : ℝ) - 1⌋₊) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop (⟨n + 1, by
    rw [mem_Ici]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)⟩ : Ici (1 : ℝ))] with t ht
  have h : (n : ℝ) + 1 ≤ t := ht
  exact Nat.le_floor (by linarith)

theorem tendsto_interpolate {a : ℕ → V} {L : V} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun t : Ici (1 : ℝ) => interpolate a t) atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ha (ε / 2) (half_pos hε))
  filter_upwards [tendsto_floor_sub_one.eventually (eventually_ge_atTop N)] with t ht
  have h : interpolate a t ∈ Metric.closedBall L (ε / 2) :=
    interpolate_mem (convex_closedBall L (ε / 2)) a t.property (hN _ ht).le
      (hN _ (ht.trans (Nat.le_succ _))).le
  exact lt_of_le_of_lt h (half_lt_self hε)

end Bost.Asymptotic
