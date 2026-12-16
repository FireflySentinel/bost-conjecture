import Bost.An.Conn.Mix

/-! # Diagonal time averaging with an even mollifier -/
open MeasureTheory Set Filter
noncomputable section
namespace Bost.An.Cn
variable {d : ℝ} {G : ℝ → ℝ}

def diagW (d u : ℝ) := ∫ w, mo d (w-u) * psi w ^ 2

theorem mo_shift_int (hd : 0 < d) (u : ℝ) : (∫ w, mo d (w-u)) = 1 := by
  rw [integral_sub_right_eq_self (μ := volume) (mo d) u,mo_int hd]

theorem mo_shift_intG (hd : 0 < d) (u : ℝ) (hg : Continuous G) :
    Integrable fun w => mo d (w-u) * G w := by
  apply (((mo_cont d).comp (continuous_id.sub continuous_const)).mul hg).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a := u-d) (b := u+d))
  intro w hw
  have h : d ≤ |w-u| := by
    by_contra! h
    rw [abs_lt] at h
    exact hw ⟨by linarith [h.1],by linarith [h.2]⟩
  simp [mo_zero hd h]

theorem diagW_err (hd : 0 < d) (u : ℝ) : |psi u ^ 2 - diagW d u| ≤ 3 * CW ^ 2 * d ^ 2 := by
  let g := fun w => psi w ^ 2
  let h := fun w => psi (u+u-w) ^ 2
  let F := fun w => psi u ^ 2 - (g w + h w) / 2
  have hg : Continuous g := psi_cont.pow 2
  have hh : Continuous h := by unfold h; fun_prop
  have hr : (∫ w, mo d (w-u) * h w) = diagW d u := by
    have he := integral_sub_left_eq_self (fun w => mo d (w-u) * psi w ^ 2) volume (u+u)
    simpa only [show ∀ w : ℝ, u+u-w-u = -(w-u) by intro w; ring,mo_even,h,diagW] using he
  have he : psi u ^ 2 - diagW d u = ∫ w, mo d (w-u) * F w := by
    have hi : Integrable fun w => (mo d (w-u) * g w + mo d (w-u) * h w) / 2 :=
      ((mo_shift_intG hd u hg).add (mo_shift_intG hd u hh)).div_const _
    have hf (w : ℝ) : mo d (w-u) * F w =
        mo d (w-u) * psi u ^ 2 - (mo d (w-u) * g w + mo d (w-u) * h w) / 2 := by unfold F; ring
    simp_rw [hf]
    rw [integral_sub (mo_shift_intG hd u continuous_const) hi,integral_div,
      integral_add (mo_shift_intG hd u hg) (mo_shift_intG hd u hh),integral_mul_const,mo_shift_int hd,hr]
    unfold g diagW
    ring
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (mo_shift_intG hd u
    (continuous_const (y := 3 * CW ^ 2 * d ^ 2))) (Eventually.of_forall fun w => ?_)).trans ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mo_nonneg hd _)]
    by_cases hw : d ≤ |w-u|
    · simp [mo_zero hd hw]
    refine mul_le_mul_of_nonneg_left ?_ (mo_nonneg hd _)
    simpa only [F,g,h,sq] using (psi_symm_err (le_of_not_ge hw) (le_of_not_ge hw))
  · rw [integral_mul_const,mo_shift_int hd,one_mul]

theorem diagW_out (hd : 0 < d) (hd' : d ≤ 1) {u : ℝ} (h : 2 < |u|) :
    diagW d u = 0 := by
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun w => ?_
  by_cases hw : psi w = 0
  · simp [hw]
  have he : d ≤ |w-u| := by
    have hh := abs_sub_le u w 0
    rw [sub_zero,sub_zero] at hh
    linarith [psi_ne hw,abs_sub_comm w u]
  simp [mo_zero hd he]

theorem win_int (hg : Continuous G) : Integrable fun w => psi w ^ 2 * G w := by
  apply ((psi_cont.pow 2).mul hg).integrable_of_hasCompactSupport
  simp only [sq]
  exact psi_supp.mul_right.mul_right

theorem diagW_avg (hd : 0 < d) (hd' : d ≤ 1) (hg : Continuous G) :
    Integrable (fun u => diagW d u * G u) ∧
      (∫ u, diagW d u * G u) = ∫ w, psi w ^ 2 * cv d G w := by
  let Q := fun t : ℝ × ℝ => mo d (t.2-t.1) * psi t.2 ^ 2 * G t.1
  have hc : Continuous Q := (((mo_cont d).comp (continuous_snd.sub continuous_fst)).mul
    ((psi_cont.comp continuous_snd).pow 2)).mul (hg.comp continuous_fst)
  have hi : Integrable Q := by
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (-2:ℝ)) (b := 2)).prod (isCompact_Icc (a := (-1:ℝ)) (b := 1)))
    intro t ht
    have hp : |t.2| ≤ 1 := psi_ne fun h => ht (by simp [Q,h])
    have hm : |t.2-t.1| < d := lt_of_not_ge fun h => ht (by simp [Q,mo_zero hd h])
    rw [abs_le] at hp
    rw [abs_lt] at hm
    exact ⟨⟨by linarith [hp.1,hm.2],by linarith [hp.2,hm.1]⟩,hp⟩
  rw [Measure.volume_eq_prod] at hi
  have he (u : ℝ) : diagW d u * G u = ∫ w, Q (u,w) := (integral_mul_const _ _).symm
  simp_rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [cv_eq,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u => by unfold Q; dsimp only; ring)

theorem diagW_int_err (hd : 0 < d) (hd' : d ≤ 1) (hg : Continuous G) (hb : ∀ u, |G u| ≤ 4) :
    |(∫ u, psi u ^ 2 * G u) - (∫ w, psi w ^ 2 * cv d G w)| ≤ 48 * CW ^ 2 * d ^ 2 := by
  obtain ⟨hi,he⟩ := diagW_avg hd hd' hg
  rw [← he,← integral_sub (win_int hg) hi]
  let F := fun u => psi u ^ 2 * G u - diagW d u * G u
  have hs (u : ℝ) (hu : u ∉ Icc (-2) 2) : F u = 0 := by
    have h : 2 < |u| := lt_of_not_ge fun he => hu (abs_le.mp he)
    have hψ : psi u = 0 := by by_contra hn; linarith [psi_ne hn]
    simp [F,hψ,diagW_out hd hd' h]
  refine (supp_integral_bound (C := 12 * CW ^ 2 * d ^ 2) (by norm_num) hs ?_).trans (by ring_nf; exact le_rfl)
  intro u _
  unfold F
  rw [← sub_mul,abs_mul]
  exact (mul_le_mul (diagW_err hd u) (hb u) (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)

end Bost.An.Cn
