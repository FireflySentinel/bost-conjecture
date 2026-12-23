module

public import Mathlib

@[expose] public section

noncomputable section

namespace Bost.Corollaries

open Filter Topology

theorem le_of_forall_pow_two_pow_le {t s M : ℝ} (hs : 0 ≤ s)
    (h : ∀ n : ℕ, t ^ 2 ^ n ≤ M * s ^ 2 ^ n) : t ≤ s := by
  by_contra hlt
  rw [not_le] at hlt
  rcases hs.eq_or_lt with rfl | hs'
  · have h0 := h 0
    simp only [pow_zero, pow_one, mul_zero] at h0
    linarith
  · have hr : 1 < t / s := (one_lt_div hs').mpr hlt
    have hT : Tendsto (fun n : ℕ => (t / s) ^ 2 ^ n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hr).comp
        (tendsto_pow_atTop_atTop_of_one_lt (α := ℕ) one_lt_two)
    obtain ⟨n, hn⟩ := (hT.eventually_gt_atTop M).exists
    have h1 := h n
    rw [div_pow, lt_div_iff₀ (pow_pos hs' _)] at hn
    linarith

theorem map_iterate_sq {L C F : Type*} [NonUnitalNonAssocSemiring L] [NonUnitalNonAssocSemiring C]
    [FunLike F L C] [NonUnitalRingHomClass F L C] (φ : F) (x : L) (n : ℕ) :
    φ ((fun y => y * y)^[n] x) = (fun y => y * y)^[n] (φ x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_mul, ih]

variable {L C F : Type*} [NonUnitalNormedRing L] [StarRing L] [NormedStarGroup L]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C]
  [FunLike F L C] [NonUnitalRingHomClass F L C] [StarHomClass F L C]

omit [StarRing L] [NormedStarGroup L] in
theorem norm_iterate_sq_le (x : L) (n : ℕ) : ‖(fun y => y * y)^[n] x‖ ≤ ‖x‖ ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul, sq]
    exact (norm_mul_le _ _).trans (mul_le_mul ih ih (norm_nonneg _) (by positivity))

omit [CStarRing C] in
theorem isSelfAdjoint_iterate_sq {z : C} (hz : IsSelfAdjoint z) (n : ℕ) :
    IsSelfAdjoint ((fun y => y * y)^[n] z) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := IsSelfAdjoint.star_mul_self ((fun y => y * y)^[n] z)
    rwa [ih.star_eq] at h

theorem norm_iterate_sq_of_isSelfAdjoint {z : C} (hz : IsSelfAdjoint z) (n : ℕ) :
    ‖(fun y => y * y)^[n] z‖ = ‖z‖ ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc ‖(fun y => y * y)^[n] z * (fun y => y * y)^[n] z‖
        = ‖star ((fun y => y * y)^[n] z) * (fun y => y * y)^[n] z‖ := by
          rw [(isSelfAdjoint_iterate_sq hz n).star_eq]
      _ = ‖(fun y => y * y)^[n] z‖ * ‖(fun y => y * y)^[n] z‖ := CStarRing.norm_star_mul_self
      _ = ‖z‖ ^ 2 ^ (n + 1) := by rw [ih, pow_succ, pow_mul, sq]

theorem norm_map_le_of_bound (φ : F) (M : ℝ) (hM : ∀ a, ‖φ a‖ ≤ M * ‖a‖) (a : L) :
    ‖φ a‖ ≤ ‖a‖ := by
  have hM' : ∀ a, ‖φ a‖ ≤ max M 0 * ‖a‖ := fun a =>
    (hM a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hsa : IsSelfAdjoint (φ (star a * a)) := by
    rw [map_mul, map_star]
    exact IsSelfAdjoint.star_mul_self _
  have hx : ‖φ (star a * a)‖ ≤ ‖star a * a‖ := by
    refine le_of_forall_pow_two_pow_le (M := max M 0) (norm_nonneg _) fun n => ?_
    rw [← norm_iterate_sq_of_isSelfAdjoint hsa n, ← map_iterate_sq]
    exact (hM' _).trans (mul_le_mul_of_nonneg_left (norm_iterate_sq_le _ _) (le_max_right _ _))
  have h2 : ‖φ a‖ * ‖φ a‖ ≤ ‖a‖ * ‖a‖ :=
    calc ‖φ a‖ * ‖φ a‖ = ‖star (φ a) * φ a‖ := CStarRing.norm_star_mul_self.symm
      _ = ‖φ (star a * a)‖ := by rw [map_mul, map_star]
      _ ≤ ‖star a * a‖ := hx
      _ ≤ ‖star a‖ * ‖a‖ := norm_mul_le _ _
      _ = ‖a‖ * ‖a‖ := by rw [norm_star]
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr h2

end Bost.Corollaries
