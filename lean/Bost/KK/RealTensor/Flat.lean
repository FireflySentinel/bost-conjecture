module

public import Bost.KK.RealTensor.SectionsNorm
public import Mathlib.Topology.UnitInterval

@[expose] public noncomputable section

open scoped unitInterval

namespace Bost.KK.RealTensor

universe u

section Density

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def endCutoff (N : ℕ) : C(I, ℝ) :=
  ⟨fun t => min 1 (N * min (t : ℝ) (1 - t)), continuous_const.min
    (continuous_const.mul (continuous_subtype_val.min
      (continuous_const.sub continuous_subtype_val)))⟩

theorem endCutoff_mem (N : ℕ) (t : I) : endCutoff N t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_min t.2.1 ?_)), min_le_left _ _⟩
  linarith [t.2.2]

theorem endCutoff_zero (N : ℕ) : endCutoff N 0 = 0 := by
  change min (1 : ℝ) (N * min (0 : ℝ) (1 - 0)) = 0
  rw [sub_zero, min_eq_left (zero_le_one' ℝ), mul_zero, min_eq_right (zero_le_one' ℝ)]

theorem endCutoff_one (N : ℕ) : endCutoff N 1 = 0 := by
  change min (1 : ℝ) (N * min (1 : ℝ) (1 - 1)) = 0
  rw [sub_self, min_eq_right (zero_le_one' ℝ), mul_zero, min_eq_right (zero_le_one' ℝ)]

theorem exists_endCutoff_close (p : C(I, V)) (h₀ : p 0 = 0) (h₁ : p 1 = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ N : ℕ, ∀ t, ‖p t - endCutoff N t • p t‖ ≤ ε := by
  obtain ⟨δ₀, hδ₀, hb₀⟩ := Metric.continuousAt_iff.1 (p.continuous.continuousAt (x := 0)) ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.1 (p.continuous.continuousAt (x := 1)) ε hε
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun t => ?_⟩
  have hc := endCutoff_mem N t
  have hsub : p t - endCutoff N t • p t = (1 - endCutoff N t) • p t := by
    rw [sub_smul, one_smul]
  rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hc.2)]
  by_cases ht : 1 ≤ (N : ℝ) * min (t : ℝ) (1 - t)
  · rw [show endCutoff N t = 1 from min_eq_left ht, sub_self, zero_mul]
    exact hε.le
  · have hN₀ : (0 : ℝ) < N := lt_trans (by positivity) hN
    have hm : min (t : ℝ) (1 - t) < δ := by
      have h₂ : (N : ℝ) * min (t : ℝ) (1 - t) < 1 := lt_of_not_ge ht
      have h₃ : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).1 hN
      exact lt_of_mul_lt_mul_left (h₂.trans h₃) hN₀.le
    have hp : ‖p t‖ ≤ ε := by
      rcases min_lt_iff.1 hm with h | h
      · have hd : dist t 0 < δ₀ := by
          rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1]
          exact h.trans_le (min_le_left _ _)
        have h' := hb₀ hd
        rw [h₀, dist_zero_right] at h'
        exact h'.le
      · have hd : dist t 1 < δ₁ := by
          rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.2 t.2.2)]
          exact h.trans_le (min_le_right _ _)
        have h' := hb₁ hd
        rw [h₁, dist_zero_right] at h'
        exact h'.le
    exact (mul_le_mul (by linarith [hc.1]) hp (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem flat_mem_of_smul (S : Submodule ℝ C(I, V)) (hS : IsClosed (S : Set C(I, V)))
    (h : ∀ (g : C(I, ℝ)) (v : V), g 0 = 0 → g 1 = 0 →
      (⟨fun t => g t • v, g.continuous.smul continuous_const⟩ : C(I, V)) ∈ S)
    (p : C(I, V)) (h₀ : p 0 = 0) (h₁ : p 1 = 0) : p ∈ S := by
  rw [← SetLike.mem_coe, ← hS.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_endCutoff_close p h₀ h₁ (show 0 < ε / 3 by positivity)
  let U (x : I) : Set I := {t | ‖p t - p x‖ < ε / 3}
  have hU (x : I) : IsOpen (U x) :=
    isOpen_lt (p.continuous.sub continuous_const).norm continuous_const
  have hxU (x : I) : x ∈ U x := by
    change ‖p x - p x‖ < ε / 3
    rw [sub_self, norm_zero]
    positivity
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  have hcover : (Set.univ : Set I) ⊆ ⋃ i : F, U i.1 := fun t ht => by
    obtain ⟨x, hx, htx⟩ := Set.mem_iUnion₂.1 (hF ht)
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, htx⟩
  obtain ⟨g, k, hg1, hgk, -, hsupp⟩ := exists_partition_data (fun i : F => U i.1)
    (fun i => hU i.1) hcover
  let q (i : F) : C(I, ℝ) := endCutoff N * (g i * g i)
  let y : C(I, V) := ∑ i : F, ⟨fun t => q i t • p i.1,
    (q i).continuous.smul continuous_const⟩
  have hy : y ∈ S := Submodule.sum_mem _ fun i _ => h (q i) (p i.1)
    (by change endCutoff N 0 * _ = 0; rw [endCutoff_zero, zero_mul])
    (by change endCutoff N 1 * _ = 0; rw [endCutoff_one, zero_mul])
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (show 0 ≤ ε / 3 + ε / 3 by positivity)).2
    fun t => ?_) (by linarith)
  have hsum : ∑ i : F, (g i * g i) t = 1 := by
    have h' := hg1 t
    rwa [finsum_eq_sum_of_fintype] at h'
  have hyt : y t = ∑ i : F, (endCutoff N t * (g i * g i) t) • p i.1 := by
    change (∑ i : F, (⟨fun t => q i t • p i.1,
      (q i).continuous.smul continuous_const⟩ : C(I, V))) t = _
    rw [ContinuousMap.sum_apply]
    rfl
  have hct : endCutoff N t • p t = ∑ i : F, (endCutoff N t * (g i * g i) t) • p t := by
    rw [← Finset.sum_smul, ← Finset.mul_sum, hsum, mul_one]
  change ‖p t - y t‖ ≤ ε / 3 + ε / 3
  have hsplit : p t - y t = (p t - endCutoff N t • p t) + (endCutoff N t • p t - y t) := by abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (hN t) ?_)
  rw [hct, hyt, ← Finset.sum_sub_distrib]
  have hb (i : F) : ‖(endCutoff N t * (g i * g i) t) • p t -
      (endCutoff N t * (g i * g i) t) • p i.1‖ ≤ (g i * g i) t * (ε / 3) := by
    have hg₀ : 0 ≤ (g i * g i) t := mul_self_nonneg (g i t)
    have hc := endCutoff_mem N t
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mul_nonneg hc.1 hg₀)]
    by_cases hz : (g i * g i) t = 0
    · rw [hz, mul_zero, zero_mul, zero_mul]
    have hk : k i t ≠ 0 := fun hk => hz (by
      have h' := DFunLike.congr_fun (hgk i) t
      change (g i * g i) t * k i t = (g i * g i) t at h'
      rw [hk, mul_zero] at h'
      exact h'.symm)
    have ht : ‖p t - p i.1‖ < ε / 3 := hsupp i t hk
    calc endCutoff N t * (g i * g i) t * ‖p t - p i.1‖ ≤ 1 * (g i * g i) t * (ε / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc.2 hg₀) ht.le (norm_nonneg _)
            (mul_nonneg zero_le_one hg₀)
      _ = _ := by rw [one_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hb i).trans_eq ?_)
  rw [← Finset.sum_mul, hsum, one_mul]

end Density

end Bost.KK.RealTensor
