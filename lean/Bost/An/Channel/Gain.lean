import Bost.An.Channel.Mean

/-! # Loss of concentration under probability averaging -/
open MeasureTheory
noncomputable section
namespace Bost.An.Ch.Summary
variable {H : Type} [Group H] {r m : ℕ} {L : WordLen H} {r' N ε : ℝ}
  (S : Summary L r r' N ε m) (F : Family H) {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem massMean (μ : Measure ℝ) [IsProbabilityMeasure μ] (U : Finset H) :
    Integrable (fun t => massA U (S.Y (F.P t))) μ ∧
    (∫ t, massA U (S.Y (F.P t)) ∂μ) = massA U (S.meanY F μ) ∧ massA U (S.meanY F μ) ≤ 1 := by
  have hm (x) (_ : x ∈ U) := S.intY F μ (x,none)
  have hi : Integrable (fun t => massA U (S.Y (F.P t))) μ := integrable_finsetSum _ hm
  have he : (∫ t, massA U (S.Y (F.P t)) ∂μ) = massA U (S.meanY F μ) := integral_finsetSum _ hm
  refine ⟨hi,he,?_⟩
  rw [← he]
  simpa using integral_mono hi (integrable_const (1:ℝ)) (fun t => S.amass (F.P t) U)

theorem mean_upper (hr : 0 < r') {U : Finset H}
    (ht : ∀ t, ∀ x ∉ U, S.A (F.P t) x = 0 ∧ S.D (F.P t) x = 0)
    (Q : H →₀ ℝ) (hq : ∀ h, Q h = ∫ t, F.P t h ∂μ) :
    pair S.K (S.meanY F μ) (S.meanY F μ) ≤
      0.8 * massA U (S.meanY F μ) + phi L r' Q + 3*ε := by
  have hm (l : Lab L r m) (hl : l ∉ box L r m U) : S.meanY F μ l = 0 := by
    unfold meanY
    simp_rw [S.outside (ht _) l hl,integral_zero]
  have he (x : H) : S.pred U (S.meanY F μ) x ≤ 0.8 + (phi L r' Q + 3*ε) := by
    obtain ⟨hi,h⟩ := F.scoreMean L r' x hq
    obtain ⟨hi',h'⟩ := S.predMean F μ U x
    have hh := integral_mono hi' (hi.add (integrable_const (3*ε))) fun t => S.pred_upper (F.prob t) U x
    rw [h',integral_add' hi (integrable_const _),h,integral_const] at hh
    simp only [probReal_univ,one_smul] at hh
    linarith [score_le_phi (L := L) hr Q x]
  rw [S.pair_eq hm]
  refine (Finset.sum_le_sum fun x (_ : x ∈ U) =>
    mul_le_mul_of_nonneg_left (he x) (integral_nonneg (fun t => S.nn (F.P t) (x,none)))).trans ?_
  rw [← Finset.sum_mul,mul_add]
  have hh := mul_le_of_le_one_left (add_nonneg (phi_nonneg (L := L) (r := r') Q)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) S.hε.le)) (S.massMean F μ U).2.2
  change massA U (S.meanY F μ) * _ + massA U (S.meanY F μ) * _ ≤ _
  linarith

theorem gain (hr : 0 < r') (Q : H →₀ ℝ) (hq : ∀ h, Q h = ∫ t, F.P t h ∂μ) :
    (∫ t, pair S.K (S.Y (F.P t)) (S.Y (F.P t)) ∂μ) - pair S.K (S.meanY F μ) (S.meanY F μ) ≥
      (∫ t, phi L r (F.P t) ∂μ) - phi L r' Q - 30*ε := by
  obtain ⟨U,hU⟩ := S.cover F.U
  have ht := fun t => hU (F.P t) (F.supp t)
  have hi := F.phiInt μ L S.hr
  obtain ⟨hm,he,_⟩ := S.massMean F μ U
  have hl := integral_mono ((hi.sub (integrable_const (8*ε))).add (hm.const_mul 0.8))
    (S.intPair F μ U ht) fun t => S.own_lower (F.prob t) (ht t)
  rw [integral_add' (hi.sub (integrable_const _)) (hm.const_mul _),
    integral_sub' hi (integrable_const _),integral_const,integral_const_mul,he] at hl
  simp only [probReal_univ,one_smul] at hl
  linarith [S.mean_upper F hr ht Q hq,S.hε]

end Bost.An.Ch.Summary
