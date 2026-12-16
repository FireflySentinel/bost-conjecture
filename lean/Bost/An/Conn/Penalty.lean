import Bost.An.Conn.Concentration

/-! # Loss at a poorly concentrated endpoint -/
open scoped ContDiff
open MeasureTheory Set
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {b : ℤ → H} {v : ℤ → ℝ}
  {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}

def Fix.width (f : Fix) : ℝ := min (1/16) (0.08 / (1 + (f.δs/2)⁻¹ * Cmu 1))

theorem Fix.width_pos (f : Fix) : 0 < f.width := by
  have := f.δs_pos
  have := Cmu_nonneg 1
  unfold width
  positivity

theorem Fix.width_le (f : Fix) : f.width ≤ 1/16 := min_le_left _ _

namespace Par
def loss (p : Par L f) (n : ℕ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) : ℝ :=
  ∫ t, (psi t)^2 * (1/5 - max 0 (p.qq n v b (s+t+1/2) - 0.8))

namespace Adm
theorem qq_low (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) {x y : ℝ}
    (hx : p.qq n v b x ≤ 0.72) (hy : |y-x| ≤ f.width) : p.qq n v b y ≤ 0.8 := by
  let D := (f.δs/2)⁻¹ * Cmu 1
  have hd : 0 ≤ D := mul_nonneg (inv_nonneg.mpr (half_pos f.δs_pos).le) (Cmu_nonneg _)
  have he : |y-x| ≤ 0.08/(1+D) := hy.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at he
  have hh : p.qq n v b y - p.qq n v b x ≤ D * |y-x| := hn.qq_lip hb hv x y
  linarith [abs_nonneg (y-x)]

theorem qq_le (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s : ℝ) : p.qq n v b s ≤ 1 := by
  obtain ⟨z,hz⟩ := exists_qmax (L := L)
    (by exact_mod_cast p.rad_pos : (0:ℝ) < rad p.R f.J f.J) (p.tP n v b s)
  rw [qq, ← hz]
  exact score_le_one (hn.tP_prob hb hv s) _

theorem qq_cont_time (hn : p.Adm n) (hb : Tame b) (v : ℤ → ℝ) :
    Continuous (p.qq n v b) := by
  obtain ⟨T,hT⟩ := exists_letters hb
  unfold qq
  simp only [tP, hb, ite_true]
  exact qmax_continuous (by exact_mod_cast p.rad_pos) T _ (fun x => avg_support hb hT _ _ _)
    (avg_smooth hb (hn.E_smooth _) (w := fun _ : ℝ => v) (fun _ => contDiff_const)
      (contDiff_id.sub contDiff_const))

theorem loss_nonneg (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s : ℝ) :
    0 ≤ p.loss n v b s := integral_nonneg fun t => mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (max_le (by norm_num) (by linarith [hn.qq_le hb hv (s+t+1/2)])))

theorem loss_lower (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) {x s : ℝ}
    (hx : p.qq n v b x ≤ 0.72) (hs : |s-x| ≤ 1/16) :
    2 * f.width / 5 ≤ p.loss n v b s := by
  let G := fun t => psi t ^ 2 * (1/5 - max 0 (p.qq n v b (s+t+1/2) - 0.8))
  have hc : Continuous G := by
    have h := hn.qq_cont_time hb v
    unfold G
    fun_prop
  have hsupp : HasCompactSupport (fun t => psi t ^ 2) := by
    simp only [sq]
    exact psi_supp.mul_right
  have hi : Integrable G := hc.integrable_of_hasCompactSupport hsupp.mul_right
  have hg (t : ℝ) : 0 ≤ G t := mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr (max_le (by norm_num) (by linarith [hn.qq_le hb hv (s+t+1/2)])))
  let u := x-s-1/2
  have hw := f.width_pos
  have hvw := f.width_le
  have hu : u-f.width ≤ u+f.width := by linarith
  have hl (t : ℝ) (ht : t ∈ Icc (u-f.width) (u+f.width)) : (1:ℝ)/5 ≤ G t := by
    obtain ⟨h₀,h₁⟩ := ht
    rw [abs_le] at hs
    unfold u at h₀ h₁
    have hψ : psi t = 1 := psi_one (by linarith [hs.2]) (by linarith [hs.1])
    have hq := hn.qq_low hb hv hx (y := s+t+1/2) (abs_le.mpr ⟨by linarith,by linarith⟩)
    unfold G
    rw [hψ, max_eq_left (sub_nonpos.mpr hq)]
    norm_num
  have hh := intervalIntegral.integral_mono_on (μ := volume) hu intervalIntegrable_const
    (hc.intervalIntegrable _ _) hl
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_of_le hu] at hh
  exact (show 2*f.width/5 = (u+f.width-(u-f.width))*(1/5) by ring).le.trans
    (hh.trans (setIntegral_le_integral hi (Filter.Eventually.of_forall hg)))

theorem transport_bad_of_work (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) {a c γ : ℝ}
    (hγ : 0 ≤ γ) (hg : 40000 * γ ≤ f.width) (hac : a+2 ≤ c) (h₉ : c ≤ a+9)
    (hw : ∀ t ∈ Icc a c, p.loss n v b t - γ/90 ≤ p.lagWork n v b t)
    (hq : min (p.qq n v b a) (p.qq n v b c) ≤ 0.72) :
    (∫ s in a..c, hn.conn.theta v b s) ≤ -(999 * γ * n) := by
  let G := fun t => γ*n/90 - hn.conn.theta v b t
  have hc : Continuous G := continuous_const.sub (hn.theta_cont hb v)
  have h₁ (t : ℝ) (ht : t ∈ Icc a c) : n * p.loss n v b t ≤ G t := by
    unfold G
    rw [hn.theta_eq hb]
    have hne := energy_nonneg p.cF (p.E n (p.lev n)) v b t
    nlinarith [mul_le_mul_of_nonneg_left (hw t ht) (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      mul_nonneg (show 0 ≤ (n:ℝ) ^ (9/8:ℝ) by positivity) hne]
  have h₂ : 0 ≤ᵐ[volume.restrict (Ioc a c)] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (mul_nonneg (Nat.cast_nonneg n) (hn.loss_nonneg hb hv t)).trans (h₁ t (Ioc_subset_Icc_self ht))
  obtain ⟨x,l,r,hx,hl,hr,hlen,hs⟩ : ∃ x l r : ℝ, p.qq n v b x ≤ 0.72 ∧ a ≤ l ∧ r ≤ c ∧
      r-l = 1/16 ∧ ∀ t ∈ Icc l r, |t-x| ≤ 1/16 := by
    rcases min_le_iff.mp hq with h|h
    · exact ⟨a,a,a+1/16,h,le_rfl,by linarith,by ring,fun t ht =>
        abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · exact ⟨c,c-1/16,c,h,by linarith,le_rfl,by ring,fun t ht =>
        abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hlr : l ≤ r := by linarith
  have hlower : ∀ t ∈ Icc l r, n * (2*f.width/5) ≤ G t := fun t ht =>
    (mul_le_mul_of_nonneg_left (hn.loss_lower hb hv hx (hs t ht)) (Nat.cast_nonneg n)).trans
      (h₁ t ⟨hl.trans ht.1, ht.2.trans hr⟩)
  have he := (intervalIntegral.integral_mono_on (μ := volume) hlr intervalIntegrable_const
    (hc.intervalIntegrable _ _) hlower).trans
    (intervalIntegral.integral_mono_interval hl hlr hr h₂ (hc.intervalIntegrable _ _))
  unfold G at he
  rw [intervalIntegral.integral_const, smul_eq_mul, hlen, intervalIntegral.integral_sub
    intervalIntegrable_const ((hn.theta_cont hb v).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at he
  nlinarith [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_right (show c-a ≤ 9 by linarith) (by positivity : 0 ≤ γ*(n:ℝ)/90)]

end Adm
end Par
end Bost.An.Cn
