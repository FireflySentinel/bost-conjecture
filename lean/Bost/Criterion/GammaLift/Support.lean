module

public import Bost.Criterion.GammaLift.Central
public import Bost.Criterion.GammaLift.Threshold

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK Analytic Statement Bost.Amenable.HigsonKasparov

universe u v

theorem exists_factor {T : Type*} [TopologicalSpace T] (h : C₀(T, ℂ)) (hh : ‖h‖ ≤ 1) :
    ∃ h₁ h₂ : C₀(T, ℂ), h = h₁ * h₂ ∧ ‖h₁‖ ≤ 1 ∧ ‖h₂‖ ≤ 1 ∧ (∀ t, h t = 0 → h₁ t = 0) ∧
      ∀ t, h t = 0 → h₂ t = 0 := by
  have hs : Continuous fun t => Real.sqrt ‖h t‖ := Real.continuous_sqrt.comp h.continuous.norm
  have h0 : Tendsto (fun t => Real.sqrt ‖h t‖) (cocompact T) (𝓝 0) := by
    have h1 := (ZeroAtInftyContinuousMapClass.zero_at_infty h).norm.sqrt
    rwa [norm_zero, Real.sqrt_zero] at h1
  have hb (t : T) : Real.sqrt ‖h t‖ ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (BoundedContinuousFunction.norm_coe_le_norm h.toBCF t).trans hh
  have hn (t : T) : ‖h t / (Real.sqrt ‖h t‖ : ℂ)‖ = Real.sqrt ‖h t‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.div_sqrt]
  have hc : Continuous fun t => h t / (Real.sqrt ‖h t‖ : ℂ) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    by_cases ht : h t = 0
    · have h1 : h t / (Real.sqrt ‖h t‖ : ℂ) = 0 := by rw [ht, zero_div]
      change Tendsto _ (𝓝 t) (𝓝 (h t / (Real.sqrt ‖h t‖ : ℂ)))
      rw [h1]
      refine squeeze_zero_norm (fun x => (hn x).le) ?_
      have h2 := hs.tendsto t
      rwa [ht, norm_zero, Real.sqrt_zero] at h2
    · have h1 : (Real.sqrt ‖h t‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr ht))
      exact h.continuous.continuousAt.div
        (Complex.continuous_ofReal.comp hs).continuousAt h1
  let h₁ : C₀(T, ℂ) := ⟨⟨_, hc⟩, squeeze_zero_norm (fun t => (hn t).le) h0⟩
  let h₂ : C₀(T, ℂ) := ⟨⟨fun t => (Real.sqrt ‖h t‖ : ℂ), Complex.continuous_ofReal.comp hs⟩, by
    have h1 := (Complex.continuous_ofReal.tendsto 0).comp h0
    rwa [Complex.ofReal_zero] at h1⟩
  refine ⟨h₁, h₂, ZeroAtInftyContinuousMap.ext fun t => ?_, ?_, ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · change h t = h t / (Real.sqrt ‖h t‖ : ℂ) * (Real.sqrt ‖h t‖ : ℂ)
    by_cases ht : h t = 0
    · rw [ht, zero_div, zero_mul]
    · rw [div_mul_cancel₀]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr ht))
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun t => (hn t).le.trans (hb t)
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun t => ?_
    change ‖(Real.sqrt ‖h t‖ : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hb t
  · change h t / (Real.sqrt ‖h t‖ : ℂ) = 0
    rw [ht, zero_div]
  · change (Real.sqrt ‖h t‖ : ℂ) = 0
    rw [ht, norm_zero, Real.sqrt_zero, Complex.ofReal_zero]

variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)
  (E : HilbertModule ℂ P.obj.alg.carrier)

def Vanishes (V : Set P.space) (h : C₀(P.space, ℂ)) : Prop := ‖h‖ ≤ 1 ∧ ∀ t ∈ V, h t = 0

theorem threshold_square_central {a : E.adjointable} (ha : IsSelfAdjoint a)
    (V : Set P.space)
    (hV : ∀ h, Vanishes P V h → ‖(1 - a * a) * central P E h‖ ≤ 1 / 4)
    (h : C₀(P.space, ℂ)) (hh : Vanishes P V h) :
    (cfc threshold a * cfc threshold a - 1) * central P E h = 0 := by
  let b : E.adjointable := cfc threshold a * cfc threshold a - 1
  let u : E.adjointable := cfc (fun t => (threshold t * threshold t - 1) * thresholdInverse t) a
  let w : E.adjointable := cfc thresholdInverse a
  have hg : Continuous fun t : ℝ => threshold t * threshold t - 1 :=
    (continuous_threshold.mul continuous_threshold).sub continuous_const
  have hu : u = w * b := by
    have h1 : cfc (fun t : ℝ => threshold t * threshold t - 1) a = b := by
      rw [cfc_sub (fun t => threshold t * threshold t) (fun _ => (1 : ℝ)) a
        (continuous_threshold.mul continuous_threshold).continuousOn continuousOn_const,
        cfc_const_one ℝ a, cfc_mul threshold threshold a continuous_threshold.continuousOn
          continuous_threshold.continuousOn]
    change cfc (fun t : ℝ => (threshold t * threshold t - 1) * thresholdInverse t) a =
      cfc thresholdInverse a * b
    rw [← h1, ← cfc_mul thresholdInverse (fun t => threshold t * threshold t - 1) a
      continuous_thresholdInverse.continuousOn hg.continuousOn]
    exact cfc_congr fun t _ => mul_comm _ _
  have hw : ‖w‖ ≤ 2 := norm_cfc_le zero_le_two fun t _ => thresholdInverse_le t
  let s : Set ℝ := (fun k => ‖b * central P E k‖) '' {k | Vanishes P V k}
  have hbdd : BddAbove s := by
    refine ⟨‖b‖, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      ((norm_central_le P E k).trans hk.1))
  have hne : s.Nonempty := ⟨_, h, hh, rfl⟩
  have hstep (k : C₀(P.space, ℂ)) (hk : Vanishes P V k) : ‖b * central P E k‖ ≤ sSup s / 2 := by
    obtain ⟨k₁, k₂, he, h1, h2, z1, z2⟩ := exists_factor k hk.1
    have hk₁ : Vanishes P V k₁ := ⟨h1, fun t ht => z1 t (hk.2 t ht)⟩
    have hk₂ : Vanishes P V k₂ := ⟨h2, fun t ht => z2 t (hk.2 t ht)⟩
    have e : b * central P E k = w * ((1 - a * a) * central P E k₁) * (b * central P E k₂) := by
      have hb : b = u * (1 - a * a) := cfc_threshold_square ha
      have hcw : Commute w (1 - a * a) := by
        have h3 : (1 : E.adjointable) - a * a = cfc (fun t : ℝ => 1 - t * t) a := by
          rw [cfc_sub (fun _ => (1 : ℝ)) (fun t => t * t) a continuousOn_const
            (continuous_id.mul continuous_id).continuousOn, cfc_const_one ℝ a,
            cfc_mul (fun t => t) (fun t => t) a continuousOn_id continuousOn_id, cfc_id' ℝ a]
        rw [h3]
        exact cfc_commute_cfc _ _ a
      have h5 : b * (1 - a * a) = (1 - a * a) * b := by
        have h3 : (1 : E.adjointable) - a * a = cfc (fun t : ℝ => 1 - t * t) a := by
          rw [cfc_sub (fun _ => (1 : ℝ)) (fun t => t * t) a continuousOn_const
            (continuous_id.mul continuous_id).continuousOn, cfc_const_one ℝ a,
            cfc_mul (fun t => t) (fun t => t) a continuousOn_id continuousOn_id, cfc_id' ℝ a]
        have h6 : b = cfc (fun t : ℝ => threshold t * threshold t - 1) a := by
          rw [cfc_sub (fun t => threshold t * threshold t) (fun _ => (1 : ℝ)) a
            (continuous_threshold.mul continuous_threshold).continuousOn continuousOn_const,
            cfc_const_one ℝ a, cfc_mul threshold threshold a continuous_threshold.continuousOn
              continuous_threshold.continuousOn]
        rw [h3, h6]
        exact cfc_commute_cfc _ _ a
      have h4 : b = w * (1 - a * a) * b := by
        conv_lhs => rw [hb, hu]
        rw [mul_assoc w b, h5, ← mul_assoc]
      have hz : central P E k = central P E k₁ * central P E k₂ := by rw [he, central_mul]
      conv_lhs => rw [h4, hz]
      simp only [mul_assoc]
      congr 2
      rw [← mul_assoc b, ← central_commute P E k₁ b, mul_assoc]
    rw [e]
    have h5 : ‖b * central P E k₂‖ ≤ sSup s := le_csSup hbdd ⟨k₂, hk₂, rfl⟩
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hw (hV k₁ hk₁) (norm_nonneg _) zero_le_two)) h5 (norm_nonneg _)
      (by norm_num)).trans_eq (by ring))
  have hS : sSup s ≤ sSup s / 2 := csSup_le hne (by
    rintro _ ⟨k, hk, rfl⟩
    exact hstep k hk)
  have h0 : 0 ≤ sSup s := le_trans (norm_nonneg _) (le_csSup hbdd ⟨h, hh, rfl⟩)
  have h1 : ‖b * central P E h‖ ≤ 0 := (le_csSup hbdd ⟨h, hh, rfl⟩).trans (by linarith)
  exact norm_le_zero_iff.mp h1

end Bost.Criterion.GammaLift
