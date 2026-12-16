import Bost.Loc.Bounds

/-! # Uniform estimates for the iterated clutching construction -/

open scoped Matrix.Norms.Operator
noncomputable section
namespace Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {L C B δ e : ℝ} {t : ℕ → ℝ}

structure Close (B δ : ℝ) (q q' : Matrix ι ι (Ell1 G 𝕜)) : Prop where
  idem : q * q = q
  norm : ‖q‖ ≤ B
  norm' : ‖q'‖ ≤ B
  near : ‖q - q'‖ ≤ B * δ

theorem Close.step {l : ι → EFin G} {q q' : Matrix ι ι (Ell1 G 𝕜)}
    (hc : Close B δ q q') (hC : Uniform 𝕜 C) (hB : 32 ≤ B) (hCB : C ≤ B)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hL : 0 ≤ L) (he : 0 ≤ e) (hs : L * (9*e) ≤ 1/2) (hr : Supp (rel m L t n l e) q')
    (r : BR 𝕜) (ht : r.2 = t n) :
    Close (B^30) δ (exactStep m n L l q r) (approxStep m n L l q' r) := by
  have hb : 1 ≤ B := by linarith
  have h1 := hC.1
  have h2 := hC.2 r.1
  have h3 : (2*C*B)^9 ≤ B^27 := by
    rw [show 27 = 3 * 9 by decide, pow_mul]
    have : 2*C*B ≤ B^3 := by
      rw [pow_succ, pow_two]
      gcongr; linarith
    gcongr
  have h4 : 18 * (2*C*B)^9 * B ≤ B^29 := by
    calc
      _ ≤ B * B^27 * B := by gcongr; linarith
      _ = _ := by ring
  have h5 : ‖exactStep m n L l q r‖ ≤ B^27 := by
    refine le_trans (norm_prodF_le h1 hb
      ((norm_dmul_le (χ := fun i => ramp (L * gap m n (l i) - r.2))
        (fun _ => ramp_nonneg _) (fun _ => ramp_le_one _) q).trans hc.norm) _ h2) ?_
    rwa [length_clList]
  have h6 : ‖exactStep m n L l q r - approxStep m n L l q' r‖ ≤ B^29 * δ := by
    have h := localized_near hL hs he h1 hb hc.idem hc.norm hc.norm' hc.near hr
      (y := BottData.Y r.1 - 1) (y' := BottData.Y' r.1 - 1)
      (by simpa using BottData.mul_Y' r.1) (by simpa using BottData.Y'_mul r.1) h2
    unfold localized χ outside at h
    rw [← ht, ← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right h4 hδ)
  refine ⟨exactStep_idem _ _ _ _ _ _, h5.trans (pow_le_pow_right₀ hb (by decide)), ?_,
    h6.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by decide)) hδ)⟩
  have h7 : B^29 * δ ≤ B^29 := mul_le_of_le_one_right (by positivity) hδ'
  have h8 : B^27 ≤ B^29 := pow_le_pow_right₀ hb (by decide)
  rw [norm_sub_rev] at h6
  refine (norm_le_norm_sub_add _ _).trans (add_le_add h6 h5 |>.trans ?_)
  rw [pow_succ B 29]
  nlinarith [mul_nonneg (show 0 ≤ B^29 by positivity) (show 0 ≤ B-2 by linarith)]


omit [BottData 𝕜] in
theorem Close.segment {q q' : Matrix ι ι (Ell1 G 𝕜)} (hc : Close B δ q q')
    (hB : 32 ≤ B) (hδ : 0 ≤ δ) (hsmall : B^3 * δ ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    4 * ‖(q + s • (q' - q)) - (q + s • (q' - q)) * (q + s • (q' - q))‖ < 1 := by
  have h1 : 1 ≤ B := by linarith
  have h2 : δ ≤ 1 := (le_mul_of_one_le_left hδ (one_le_pow₀ h1)).trans hsmall
  have hd : ‖q' - q‖ ≤ B*δ := by rw [norm_sub_rev]; exact hc.near
  have hd' := hd.trans (mul_le_of_le_one_right (by linarith : 0 ≤ B) h2)
  calc
    _ ≤ 4 * (‖q' - q‖ * (1 + 2*‖q‖ + ‖q' - q‖)) :=
      mul_le_mul_of_nonneg_left (norm_segment_le hc.idem hs hs') (by norm_num)
    _ ≤ 4 * (B*δ * (4*B)) := by gcongr; linarith [hc.norm]
    _ = (16 * B^2) * δ := by ring
    _ ≤ (B^3 / 2) * δ := by
      gcongr
      nlinarith [mul_nonneg (show 0 ≤ B^2 by positivity) (show 0 ≤ B-32 by linarith)]
    _ < _ := by linarith

omit [BottData 𝕜] in
theorem Close.defect {q q' : Matrix ι ι (Ell1 G 𝕜)} (hc : Close B δ q q')
    (hB : 32 ≤ B) (hδ : 0 ≤ δ) (hsmall : B^3 * δ ≤ 1) : 4 * ‖q' - q' * q'‖ < 1 := by
  simpa only [one_smul, add_sub_cancel] using hc.segment hB hδ hsmall zero_le_one le_rfl

omit [BottData 𝕜] in
theorem Close.initial {q : Matrix ι ι (Ell1 G 𝕜)} {Λ : ℝ} (hΛ : 2 ≤ Λ)
    (hB : 32 * Λ ≤ B) (hδ : 8 * δ ≤ 1) (hn : ‖q‖ ≤ Λ) (hd : ‖q*q - q‖ ≤ δ) :
    Close B δ (idemFix q) q := by
  rw [norm_sub_rev] at hd
  have h0 : 0 ≤ δ := (norm_nonneg _).trans hd
  have h1 : 8 * ‖q - q*q‖ ≤ 1 := by linarith
  have h2 := norm_idemFix_sub_le' h1
  have h3 : ‖idemFix q - q‖ ≤ (2*Λ + 1) * (2 * δ) := h2.trans (by gcongr)
  refine ⟨idemFix_mul_self (by linarith [norm_nonneg (q - q*q)]), ?_, by linarith, ?_⟩
  · refine (norm_le_norm_sub_add (idemFix q) q).trans ?_
    nlinarith [mul_nonneg (show 0 ≤ 2*Λ+1 by linarith) (show 0 ≤ 1-2*δ by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ B - (2*Λ+1)*2 by linarith) h0]

end Bost.Loc
