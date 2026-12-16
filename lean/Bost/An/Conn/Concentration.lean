import Bost.An.Conn.Transport

/-! # Uniform variation of the concentration in the last window -/
open scoped ContDiff
open MeasureTheory Set
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ}
  {v : ℤ → ℝ} {a d : ℝ} {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}

omit [Group H] in
theorem ev_avg_cv (hb : Tame b) (hE : Dist E a) (hd : 0 < d)
    (v : ℤ → ℝ) (φ : H → ℝ) (t : ℝ) :
    ev φ (avg (cv d E) v b t) = cv d (fun u => ev φ (avg E v b u)) t := by
  classical
  let T := Set.Finite.toFinset (show {m | b m ≠ b (m+1)}.Finite from hb)
  let J := fun i => φ (b i) - φ (b (i+1))
  have he (G : ℝ → ℝ) (u : ℝ) : ev φ (avg G v b u) =
      φ (bL b) - ∑ i ∈ T, G (u - v i) * J i := by
    rw [ev_avg hb]
    congr 1
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h
    exact hi (by simp [h])
  have hi (i : ℤ) : Integrable (fun w => mo d w * E (t-v i-w) * J i) :=
    (hE.mul_int (mo_integrable hd) (t-v i)).mul_const _
  rw [he]
  unfold cv
  simp_rw [he, mul_sub, Finset.mul_sum, ← mul_assoc,
    show ∀ (w : ℝ) (i : ℤ), t-w-v i = t-v i-w by intros; ring]
  rw [integral_sub ((mo_integrable hd).mul_const _) (integrable_finsetSum _ fun i _ => hi i),
    integral_mul_const, mo_int hd, one_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_mul_const]

theorem cv_lip {G : ℝ → ℝ} (hd : 0 < d) (hg : Continuous G) (hb : ∀ x, |G x| ≤ 1)
    (x y : ℝ) : |cv d G y - cv d G x| ≤ d⁻¹ * Cmu 1 * |y - x| := by
  have hf := (cv_smooth hd hg.locallyIntegrable).differentiable (by simp)
  have h (t : ℝ) : ‖deriv (cv d G) t‖ ≤ d⁻¹ * Cmu 1 := by
    rw [Real.norm_eq_abs, ← iteratedDeriv_one, cv_iter hd hg.locallyIntegrable 1,
      ← pow_one d⁻¹, ← mo_iter_int hd 1]
    have hi := mo_iter_integrable hd 1
    have hj : Integrable (fun w => iteratedDeriv 1 (mo d) w * G (t-w)) :=
      hi.mul_bdd (c := 1) (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => hb _)
    refine abs_integral_le_integral_abs.trans (integral_mono hj.abs hi.abs fun w => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb _)
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hf t) (fun t _ => h t) (mem_univ x) (mem_univ y)

theorem score_cv_lip (L : WordLen H) (r : ℝ) (hb : Tame b) (hv : Monotone v)
    (hd : 0 < d) (hE : Dist E a) (hs : ContDiff ℝ ∞ E) (z : H) (x y : ℝ) :
    |score L r (avg (cv d E) v b y) z - score L r (avg (cv d E) v b x) z| ≤
      d⁻¹ * Cmu 1 * |y-x| := by
  let φ := fun h => tent r (L.len (h⁻¹ * z))
  let G := fun u => score L r (avg E v b u) z
  have he (u : ℝ) : score L r (avg (cv d E) v b u) z = cv d G u := ev_avg_cv hb hE hd v φ u
  obtain ⟨T,hT⟩ := exists_letters hb
  have hg : Continuous G := ((Sm_score z).comp_map T (fun u => avg E v b u)
    (fun _ => avg_support hb hT _ _ _)
    (avg_smooth hb hs (w := fun _ : ℝ => v) (fun _ => contDiff_const) contDiff_id)).continuous
  rw [he, he]
  exact cv_lip hd hg (fun u => by
    have h := avg_prob hb hE hv u
    unfold G
    rw [abs_of_nonneg (score_nonneg h z)]
    exact score_le_one h z) x y

theorem Par.Adm.qq_lip (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (x y : ℝ) :
    p.qq n v b y - p.qq n v b x ≤ (f.δs / 2)⁻¹ * Cmu 1 * |y-x| := by
  have hJ : 0 < f.J := Nat.pos_of_ne_zero fun h => by
    have h' := f.J_big
    norm_num [h] at h'
  have hr : (0 : ℝ) < rad p.R f.J f.J := by exact_mod_cast p.rad_pos
  obtain ⟨z,hz⟩ := exists_qmax (L := L) hr (p.tP n v b y)
  have hx := score_le_qmax (L := L) hr (p.tP n v b x) z
  rw [qq, qq, ← hz]
  refine (sub_le_sub_left hx _).trans ?_
  rw [tP, tP, ite_eq_left hb, ite_eq_left hb]
  have h := hn.dl_last
  have hlev := hJ.trans_le hn.J_le_lev
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hlev.ne'
  rw [hk] at h ⊢
  have he : p.E n (k+1) = cv (p.dl n (k+1)) (p.E n k) := rfl
  rw [he]
  have h₁ := score_cv_lip L (rad p.R f.J f.J) hb hv (hn.dl_pos (k+1))
    (hn.E_dist (j := k) (by omega)) (hn.E_smooth k) z (x-1/2) (y-1/2)
  rw [sub_sub_sub_cancel_right] at h₁
  have hh : (p.dl n (k+1))⁻¹ ≤ (f.δs/2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (half_pos f.δs_pos) h.le
  exact (le_abs_self _).trans (h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (Cmu_nonneg _)) (abs_nonneg _)))

end Bost.An.Cn
