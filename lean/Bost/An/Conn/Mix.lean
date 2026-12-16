import Bost.An.Conn.Window

/-! # Two-point averaging with reflection about the midpoint -/
open MeasureTheory Set Filter
noncomputable section
namespace Bost.An.Cn
variable {d : ℝ}

def mix (d : ℝ) (z : ℝ × ℝ) (w : ℝ) := mo d (w-z.1) * mo d (w-z.2)
def mixW (d : ℝ) (z : ℝ × ℝ) := ∫ w, mix d z w * psi w ^ 2
def rhoD (d : ℝ) (z : ℝ × ℝ) := d⁻¹ * rho ((z.2-z.1)/d)

theorem mix_cont (d : ℝ) : Continuous (fun t : (ℝ × ℝ) × ℝ => mix d t.1 t.2) :=
  ((mo_cont d).comp (continuous_snd.sub continuous_fst.fst)).mul
    ((mo_cont d).comp (continuous_snd.sub continuous_fst.snd))

theorem mix_reflect (d : ℝ) (z : ℝ × ℝ) (w : ℝ) : mix d z (z.1+z.2-w) = mix d z w := by
  unfold mix
  rw [show z.1+z.2-w-z.1 = -(w-z.2) by ring, show z.1+z.2-w-z.2 = -(w-z.1) by ring,
    mo_even, mo_even, mul_comm]

theorem mix_supp (hd : 0 < d) {z : ℝ × ℝ} {w : ℝ} (h : mix d z w ≠ 0) :
    |w-z.1| < d ∧ |w-z.2| < d := by
  constructor
  · exact lt_of_not_ge fun he => h (by simp [mix,mo_zero hd he])
  · exact lt_of_not_ge fun he => h (by simp [mix,mo_zero hd he])

theorem mix_integrable (hd : 0 < d) (z : ℝ × ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable fun w => mix d z w * g w := by
  have hc : Continuous (fun w => mix d z w * g w) :=
    ((mix_cont d).comp (continuous_const.prodMk continuous_id)).mul hg
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := z.1-d) (b := z.1+d))
  intro w hw
  have h := abs_lt.mp (mix_supp hd (show mix d z w ≠ 0 by
    intro h; exact hw (by simp [h]))).1
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem mixW_reflect (d : ℝ) (z : ℝ × ℝ) :
    (∫ w, mix d z w * psi (z.1+z.2-w) ^ 2) = mixW d z := by
  have he := integral_sub_left_eq_self (fun w => mix d z w * psi w ^ 2) volume (z.1+z.2)
  simpa only [mix_reflect,mixW] using he

theorem mixW_err (hd : 0 < d) (z : ℝ × ℝ) :
    |rhoD d z * (psi z.1 * psi z.2) - mixW d z| ≤ rhoD d z * (3 * CW ^ 2 * d ^ 2) := by
  let F := fun w => psi z.1 * psi z.2 - (psi w ^ 2 + psi (z.1+z.2-w) ^ 2) / 2
  have hc : Continuous F := by unfold F; fun_prop
  have hr : rhoD d z = ∫ w, mix d z w := rho_scale hd z.1 z.2
  have he : rhoD d z * (psi z.1 * psi z.2) - mixW d z = ∫ w, mix d z w * F w := by
    let g := fun w => psi w ^ 2
    let h := fun w => psi (z.1+z.2-w) ^ 2
    have hg : Continuous g := psi_cont.pow 2
    have hh : Continuous h := by unfold h; fun_prop
    have hf : ∀ w, mix d z w * F w =
        mix d z w * (psi z.1 * psi z.2) - (mix d z w * g w + mix d z w * h w) / 2 :=
      fun w => by unfold F g h; ring
    have hj : Integrable fun w => (mix d z w * g w + mix d z w * h w) / 2 :=
      ((mix_integrable hd z hg).add (mix_integrable hd z hh)).div_const _
    simp_rw [hf]
    rw [integral_sub (mix_integrable hd z continuous_const)
      hj,
      integral_div,integral_add (mix_integrable hd z hg) (mix_integrable hd z hh),
      integral_mul_const,← hr]
    unfold g h
    rw [mixW_reflect]
    unfold mixW
    ring
  rw [he,hr,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono (mix_integrable hd z hc).abs
    (mix_integrable hd z continuous_const) fun w => ?_)
  have h : 0 ≤ mix d z w := mul_nonneg (mo_nonneg hd _) (mo_nonneg hd _)
  rw [abs_mul,abs_of_nonneg h]
  by_cases hm : mix d z w = 0
  · simp [hm]
  exact mul_le_mul_of_nonneg_left (psi_symm_err (mix_supp hd hm).1.le (mix_supp hd hm).2.le) h

theorem rhoD_int (hd : 0 < d) (u : ℝ) : (∫ v, rhoD d (u,v)) = 1 := by
  rw [← integral_add_right_eq_self (fun v => rhoD d (u,v)) u]
  simp only [rhoD, add_sub_cancel_right, div_eq_inv_mul]
  rw [integral_const_mul, Measure.integral_comp_inv_mul_left rho d, rho_int, abs_of_pos hd,
    smul_eq_mul, mul_one, inv_mul_cancel₀ hd.ne']

theorem rhoD_integrable (hd : 0 < d) (u : ℝ) : Integrable (fun v => rhoD d (u,v)) := by
  have hc : Continuous (fun v => rhoD d (u,v)) := by unfold rhoD; fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := u-2*d) (b := u+2*d))
  intro v hv
  have h : |(v-u)/d| < 2 := lt_of_not_ge fun he => hv (by simp [rhoD,rho_zero he])
  rw [abs_div,abs_of_pos hd,div_lt_iff₀ hd,abs_lt] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem psi_ne {w : ℝ} (hw : psi w ≠ 0) : |w| ≤ 1 := by
  have h : w ∈ Ioo (-(3/4)) (-(1/4)) := Classical.byContradiction fun hh => hw (psi_zero hh)
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

theorem mixW_out (hd : 0 < d) (hd' : d ≤ 1) {z : ℝ × ℝ} (h : 2 < |z.1|) :
    mixW d z = 0 := by
  unfold mixW
  rw [← integral_zero ℝ ℝ]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : psi w = 0
  · simp [hw]
  have he : mix d z w = 0 := by
    by_contra hn
    have hh := abs_sub_le z.1 w 0
    rw [sub_zero,sub_zero] at hh
    linarith [(mix_supp hd hn).1,psi_ne hw,abs_sub_comm w z.1]
  simp [he]

variable {G : ℝ × ℝ → ℝ}

theorem mixW_int_err (hd : 0 < d) (hd' : d ≤ 1) (hb : ∀ z, |G z| ≤ 4)
    (hi : Integrable (cross d G)) (hj : Integrable fun z => mixW d z * G z) :
    |(∫ z, cross d G z) - (∫ z, mixW d z * G z)| ≤ 48 * CW ^ 2 * d ^ 2 := by
  let F := fun z => cross d G z - mixW d z * G z
  have hF : Integrable F := hi.sub hj
  rw [← integral_sub hi hj]
  change |∫ z, F z| ≤ _
  rw [Measure.volume_eq_prod] at hF ⊢
  rw [integral_prod _ hF]
  have hs (u : ℝ) (hu : u ∉ Icc (-2) 2) : (∫ v, F (u,v)) = 0 := by
    have h : 2 < |u| := lt_of_not_ge fun he => hu (abs_le.mp he)
    have hψ : psi u = 0 := by by_contra hn; linarith [psi_ne hn]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun v => by
      unfold F
      dsimp only
      rw [mixW_out hd hd' (z := (u,v)) h]
      simp [cross,hψ])
  refine (supp_integral_bound (C := 12 * CW ^ 2 * d ^ 2) (by norm_num) hs ?_).trans (by ring_nf; exact le_rfl)
  intro u _
  have he : (∫ v, rhoD d (u,v) * (12 * CW ^ 2 * d ^ 2)) = 12 * CW ^ 2 * d ^ 2 := by
    rw [integral_mul_const,rhoD_int hd,one_mul]
  rw [← Real.norm_eq_abs, ← he]
  refine norm_integral_le_of_norm_le ((rhoD_integrable hd u).mul_const _) (Eventually.of_forall fun v => ?_)
  let z := (u,v)
  have h : F z = (rhoD d z * (psi z.1 * psi z.2) - mixW d z) * G z := by
    unfold F cross rhoD
    ring
  rw [Real.norm_eq_abs]
  change |F z| ≤ _
  rw [h,abs_mul]
  have hr : 0 ≤ rhoD d z := mul_nonneg (inv_nonneg.mpr hd.le) (rho_nonneg _)
  refine (mul_le_mul (mixW_err hd z) (hb z) (abs_nonneg _) (by positivity)).trans ?_
  change _ ≤ rhoD d z * _
  exact le_of_eq (by ring)

theorem mix_integrable_prod (hd : 0 < d) (hd' : d ≤ 1) (hg : Measurable G)
    (hb : ∀ z, |G z| ≤ 4) :
    Integrable fun t : (ℝ × ℝ) × ℝ => mix d t.1 t.2 * psi t.2 ^ 2 * G t.1 := by
  let Q := fun t : (ℝ × ℝ) × ℝ => mix d t.1 t.2 * psi t.2 ^ 2
  have hc : Continuous Q := (mix_cont d).mul ((psi_cont.comp continuous_snd).pow 2)
  have hi : Integrable Q := by
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (((isCompact_Icc (a := (-2:ℝ)) (b := 2)).prod
        (isCompact_Icc (a := (-2:ℝ)) (b := 2))).prod (isCompact_Icc (a := (-1:ℝ)) (b := 1)))
    intro t ht
    have hp : |t.2| ≤ 1 := psi_ne fun h => ht (by simp [Q,h])
    have hm := mix_supp hd (show mix d t.1 t.2 ≠ 0 from fun h => ht (by simp [Q,h]))
    have h (x : ℝ) (hx : |t.2-x| < d) : x ∈ Icc (-2) 2 := by
      rw [abs_le] at hp
      rw [abs_lt] at hx
      exact ⟨by linarith [hp.1,hx.2],by linarith [hp.2,hx.1]⟩
    exact ⟨⟨h _ hm.1,h _ hm.2⟩,abs_le.mp hp⟩
  exact hi.mul_bdd (c := 4) (hg.comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hb _)

theorem mix_avg (hd : 0 < d) (hd' : d ≤ 1) (hg : Measurable G)
    (hb : ∀ z, |G z| ≤ 4) :
    Integrable (fun z => mixW d z * G z) ∧
      (∫ z, mixW d z * G z) = ∫ w, psi w ^ 2 * (∫ z, mix d z w * G z) := by
  have hi := mix_integrable_prod hd hd' hg hb
  rw [Measure.volume_eq_prod] at hi
  have he (z : ℝ × ℝ) : mixW d z * G z = ∫ w, mix d z w * psi w ^ 2 * G z :=
    (integral_mul_const _ _).symm
  simp_rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; ring)

end Bost.An.Cn
