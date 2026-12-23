module

public import Bost.Criterion.GammaLift.Central
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

def radius : ℝ := Real.sqrt (1 / 2)

theorem radius_pos : 0 < radius := Real.sqrt_pos.mpr (by norm_num)

theorem radius_sq : radius * radius = 1 / 2 := Real.mul_self_sqrt (by norm_num)

def level (t : ℝ) : ℝ := max |t| radius

theorem level_pos (t : ℝ) : 0 < level t := lt_of_lt_of_le radius_pos (le_max_right _ _)

def threshold (t : ℝ) : ℝ := t / level t

def thresholdQuotient (t : ℝ) : ℝ :=
  t * ((1 / 2) / max (1 - t * t) (1 / 2)) / (level t * (1 + level t))

def thresholdInverse (t : ℝ) : ℝ := (max (1 - t * t) (1 / 2))⁻¹

theorem continuous_level : Continuous level := continuous_abs.max continuous_const

theorem continuous_threshold : Continuous threshold :=
  continuous_id.div continuous_level fun t => (level_pos t).ne'

theorem continuous_thresholdDenominator : Continuous fun t : ℝ => max (1 - t * t) (1 / 2) :=
  (continuous_const.sub (continuous_id.mul continuous_id)).max continuous_const

theorem thresholdDenominator_pos (t : ℝ) : (0 : ℝ) < max (1 - t * t) (1 / 2) :=
  lt_of_lt_of_le (by norm_num) (le_max_right _ _)

theorem continuous_thresholdQuotient : Continuous thresholdQuotient :=
  (continuous_id.mul (continuous_const.div continuous_thresholdDenominator fun t =>
    (thresholdDenominator_pos t).ne')).div
      (continuous_level.mul (continuous_const.add continuous_level)) fun t =>
        (mul_pos (level_pos t) (add_pos one_pos (level_pos t))).ne'

theorem continuous_thresholdInverse : Continuous thresholdInverse :=
  continuous_thresholdDenominator.inv₀ fun t => (thresholdDenominator_pos t).ne'

theorem threshold_neg (t : ℝ) : threshold (-t) = -threshold t := by
  rw [threshold, threshold, level, level, abs_neg, neg_div]

theorem level_of_radius_le {t : ℝ} (h : radius ≤ |t|) : level t = |t| := max_eq_left h

theorem level_of_le_radius {t : ℝ} (h : |t| ≤ radius) : level t = radius := max_eq_right h

theorem abs_threshold_le (t : ℝ) : |threshold t| ≤ 1 := by
  rw [threshold, abs_div, abs_of_pos (level_pos t)]
  exact (div_le_one (level_pos t)).mpr (le_max_left _ _)

theorem threshold_square_of_radius_le {t : ℝ} (h : radius ≤ |t|) :
    threshold t * threshold t = 1 := by
  have h0 : t ≠ 0 := abs_pos.mp (lt_of_lt_of_le radius_pos h)
  rw [threshold, level_of_radius_le h, div_mul_div_comm, abs_mul_abs_self, div_self]
  exact mul_ne_zero h0 h0

theorem threshold_sub (t : ℝ) :
    threshold t - t = (1 - t * t) * thresholdQuotient t := by
  have hr := radius_pos
  have hsq := radius_sq
  have h2 : t * t = |t| * |t| := (abs_mul_abs_self t).symm
  rcases le_total radius |t| with h | h
  · have h3 : (1 : ℝ) / 2 ≥ 1 - t * t := by
      rw [h2, ← hsq]
      nlinarith [mul_le_mul h h hr.le (abs_nonneg t)]
    have h0 : (0 : ℝ) < |t| := lt_of_lt_of_le hr h
    have h4 : |t| ≠ 0 := h0.ne'
    have h5 : 1 + |t| ≠ 0 := (add_pos one_pos h0).ne'
    rw [thresholdQuotient, threshold, level_of_radius_le h, max_eq_right h3,
      div_self (by norm_num : (1 : ℝ) / 2 ≠ 0), mul_one, h2]
    field_simp
    ring
  · have h3 : (1 : ℝ) / 2 ≤ 1 - t * t := by
      rw [h2, ← hsq]
      have h6 := mul_le_mul h h (abs_nonneg t) hr.le
      nlinarith
    have h4 : radius ≠ 0 := hr.ne'
    have h5 : 1 + radius ≠ 0 := (add_pos one_pos hr).ne'
    have h6 : 1 - t * t ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) h3).ne'
    rw [thresholdQuotient, threshold, level_of_le_radius h, max_eq_left h3]
    have h7 : (1 - t * t) * (t * ((1 / 2) / (1 - t * t)) / (radius * (1 + radius))) =
        t * (1 / 2) / (radius * (1 + radius)) := by
      rw [← mul_div_assoc, mul_left_comm, mul_div_cancel₀ _ h6]
    rw [h7, div_sub' h4, div_eq_div_iff h4 (mul_ne_zero h4 h5)]
    linear_combination (-(radius * t)) * hsq

theorem threshold_square_sub (t : ℝ) :
    threshold t * threshold t - 1 =
      (threshold t * threshold t - 1) * thresholdInverse t * (1 - t * t) := by
  have hr := radius_pos
  have hsq := radius_sq
  have h2 : t * t = |t| * |t| := (abs_mul_abs_self t).symm
  rcases le_total radius |t| with h | h
  · rw [threshold_square_of_radius_le h, sub_self, zero_mul, zero_mul]
  · have h3 : (1 : ℝ) / 2 ≤ 1 - t * t := by
      rw [h2, ← hsq]
      have h6 := mul_le_mul h h (abs_nonneg t) hr.le
      nlinarith
    have h6 : 1 - t * t ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) h3).ne'
    rw [thresholdInverse, max_eq_left h3, mul_assoc, inv_mul_cancel₀ h6, mul_one]

theorem thresholdInverse_le (t : ℝ) : |thresholdInverse t| ≤ 2 := by
  rw [thresholdInverse, abs_inv, abs_of_pos (thresholdDenominator_pos t)]
  have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right (1 - t * t) (1 / 2))
  exact h.trans_eq (by norm_num)

section Calculus

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

theorem spectrum_subset_of_norm_le {a : 𝒜} (ha : ‖a‖ ≤ 1) : spectrum ℝ a ⊆ {t | |t| ≤ 1} := by
  intro t ht
  have : Nontrivial 𝒜 := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    rw [spectrum.of_subsingleton] at ht
    exact ht
  exact (spectrum.norm_le_norm_of_mem ht).trans ha

theorem cfc_threshold_sub {a : 𝒜} (hs : IsSelfAdjoint a) :
    cfc threshold a - a = (1 - a * a) * cfc thresholdQuotient a := by
  have h1 : cfc (fun t => threshold t - t) a = cfc threshold a - a := by
    rw [cfc_sub threshold (fun t => t) a continuous_threshold.continuousOn
      continuousOn_id, cfc_id' ℝ a]
  have h2 : cfc (fun t => (1 - t * t) * thresholdQuotient t) a =
      (1 - a * a) * cfc thresholdQuotient a := by
    rw [cfc_mul (fun t => 1 - t * t) thresholdQuotient a
      (continuous_const.sub (continuous_id.mul continuous_id)).continuousOn
      continuous_thresholdQuotient.continuousOn,
      cfc_sub (fun _ => (1 : ℝ)) (fun t => t * t) a continuousOn_const
        (continuous_id.mul continuous_id).continuousOn,
      cfc_const_one ℝ a, cfc_mul (fun t => t) (fun t => t) a continuousOn_id continuousOn_id,
      cfc_id' ℝ a]
  rw [← h1, ← h2]
  exact cfc_congr fun t _ => threshold_sub t

theorem cfc_threshold_square {a : 𝒜} (hs : IsSelfAdjoint a) :
    cfc threshold a * cfc threshold a - 1 =
      cfc (fun t => (threshold t * threshold t - 1) * thresholdInverse t) a * (1 - a * a) := by
  have hg : Continuous fun t : ℝ => threshold t * threshold t - 1 :=
    (continuous_threshold.mul continuous_threshold).sub continuous_const
  have h1 : cfc (fun t : ℝ => threshold t * threshold t - 1) a =
      cfc threshold a * cfc threshold a - 1 := by
    rw [cfc_sub (fun t => threshold t * threshold t) (fun _ => (1 : ℝ)) a
      (continuous_threshold.mul continuous_threshold).continuousOn continuousOn_const,
      cfc_const_one ℝ a, cfc_mul threshold threshold a continuous_threshold.continuousOn
        continuous_threshold.continuousOn]
  have h2 : cfc (fun t : ℝ => 1 - t * t) a = 1 - a * a := by
    rw [cfc_sub (fun _ => (1 : ℝ)) (fun t => t * t) a continuousOn_const
      (continuous_id.mul continuous_id).continuousOn, cfc_const_one ℝ a,
      cfc_mul (fun t => t) (fun t => t) a continuousOn_id continuousOn_id, cfc_id' ℝ a]
  rw [← h1, ← h2, ← cfc_mul (fun t => (threshold t * threshold t - 1) * thresholdInverse t)
    (fun t => 1 - t * t) a (hg.mul continuous_thresholdInverse).continuousOn
    (continuous_const.sub (continuous_id.mul continuous_id)).continuousOn]
  exact cfc_congr fun t _ => threshold_square_sub t

end Calculus

end Bost.Criterion.GammaLift
