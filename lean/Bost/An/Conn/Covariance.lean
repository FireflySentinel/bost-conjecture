import Bost.An.Conn.Mollified

/-! # From pointwise gain under averaging to the lag work estimate -/
open MeasureTheory Set Filter
noncomputable section
namespace Bost.An.Cn
variable {G : ℝ × ℝ → ℝ} {d : ℝ}

theorem cross_int_bdd (hg : Measurable G) (hb : ∀ z, |G z| ≤ 4) :
    Integrable (cross d G) := by
  have hi := (cross_int d (continuous_const (y := (1:ℝ)))).mul_bdd (c := 4)
    hg.aestronglyMeasurable (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  unfold cross
  simpa only [cross,mul_one,mul_assoc] using hi

theorem edgeSymm_int_bdd (hd : 0 < d) (hg : Measurable G) (hb : ∀ z, |G z| ≤ 4) :
    Integrable (edgeSymm d G) := by
  have hi := (edge_symm hd (continuous_const (y := (1:ℝ))) (fun _ => rfl)).1.mul_bdd (c := 4)
    hg.aestronglyMeasurable (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  unfold edgeSymm
  simpa only [edgeSymm,mul_one] using hi

def wint (g : ℝ → ℝ) := ∫ w, psi w ^ 2 * g w
def avgPair (d : ℝ) (G : ℝ × ℝ → ℝ) (w : ℝ) := ∫ z, mix d z w * G z

theorem avgPair_int (hd : 0 < d) (hd' : d ≤ 1) (hg : Measurable G)
    (hb : ∀ z, |G z| ≤ 4) : Integrable fun w => psi w ^ 2 * avgPair d G w := by
  have hi := mix_integrable_prod hd hd' hg hb
  rw [Measure.volume_eq_prod] at hi
  refine hi.integral_prod_right.congr (Eventually.of_forall fun w => ?_)
  dsimp only
  unfold avgPair
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; ring)

theorem psi_sq_int : (∫ w, psi w ^ 2) ≤ 1 := by
  have hs (u : ℝ) (hu : u ∉ Icc (-(3/4)) (-(1/4))) : psi u ^ 2 = 0 := by
    rw [psi_zero (fun h => hu (Ioo_subset_Icc_self h)),zero_pow (by decide : 2 ≠ 0)]
  refine (le_abs_self _).trans ((supp_integral_bound (C := 1) (by norm_num) hs ?_).trans (by norm_num))
  intro x _
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_psi_le _)

theorem wint_gain {P Q A B : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hP : Continuous P) (hQ : Continuous Q) (hA : Continuous A)
    (hB : Integrable fun w => psi w ^ 2 * B w)
    (h : ∀ w, P w - Q w - ε ≤ A w - B w) :
    wint P - wint Q - ε ≤ wint A - wint B := by
  have he : Integrable fun w => psi w ^ 2 * ε := win_int continuous_const
  have he' : Integrable fun w => psi w ^ 2 * P w - psi w ^ 2 * Q w := (win_int hP).sub (win_int hQ)
  have hh := integral_mono (he'.sub he) ((win_int hA).sub hB) (fun w => by
    change psi w ^ 2 * P w - psi w ^ 2 * Q w - psi w ^ 2 * ε ≤ psi w ^ 2 * A w - psi w ^ 2 * B w
    simp only [← mul_sub]
    exact mul_le_mul_of_nonneg_left (h w) (sq_nonneg _))
  simp only [Pi.sub_apply] at hh
  rw [integral_sub he' he, integral_sub (win_int hP) (win_int hQ),integral_mul_const,
    integral_sub (win_int hA) hB] at hh
  exact le_trans (sub_le_sub_left (mul_le_of_le_one_left hε psi_sq_int) _) hh

theorem covariance_lower (hd : 0 < d) (hd' : d ≤ 1) (hg : Measurable G) (hb : ∀ z, |G z| ≤ 4)
    (hc : Continuous fun u => G (u,u)) {P Q : ℝ → ℝ} {ε W : ℝ} (hε : 0 ≤ ε)
    (hP : Continuous P) (hp : ∀ u, |P u| ≤ 4) (hQ : Continuous Q)
    (h : ∀ w, cv d P w - Q w - ε ≤ cv d (fun u => G (u,u)) w - avgPair d G w)
    (hW : W = wint (fun u => G (u,u)) - (∫ z, cross d G z) - 1/4 * ∫ z, edgeSymm d G z) :
    wint P - wint Q - ε - 152 * CW ^ 2 * d ^ 2 ≤ W := by
  have h₀ := wint_gain hε (cv_smooth hd hP.locallyIntegrable).continuous hQ
    (cv_smooth hd hc.locallyIntegrable).continuous (avgPair_int hd hd' hg hb) h
  have h₁ := diagW_int_err hd hd' hP hp
  have h₂ := diagW_int_err hd hd' hc (fun u => hb (u,u))
  obtain ⟨hi,he⟩ := mix_avg hd hd' hg hb
  have h₃ := mixW_int_err hd hd' hb (cross_int_bdd hg hb) hi
  rw [he] at h₃
  have h₄ := edge_bound hd hb (edgeSymm_int_bdd hd hg hb)
  rw [hW]
  unfold wint avgPair at *
  linarith only [h₀,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₃).2,(abs_le.mp h₄).2]

end Bost.An.Cn
