module

public import Bost.LocallyCompact.CosetDyadicEnergy

@[expose] public section

noncomputable section
open scoped Classical

namespace Bost.LocallyCompact

def spatialTolerance (ε : ℝ) (j : ℕ) : ℝ := ε/(1+j:ℝ)^2

def spatialSharpness (b ε : ℝ) (j : ℕ) : ℝ := 20*b/(spatialTolerance ε j)

theorem spatialTolerance_pos {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    0 < spatialTolerance ε j := by unfold spatialTolerance; positivity

theorem spatialTolerance_le {ε : ℝ} (hε : 0 ≤ ε) (j : ℕ) :
    spatialTolerance ε j ≤ ε := by
  unfold spatialTolerance
  exact div_le_self hε (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

theorem spatialTolerance_sum_le {ε : ℝ} (hε : 0 ≤ ε) (l : ℕ) :
    (∑ j : Fin l, spatialTolerance ε j) ≤ 2*ε := by
  rw [Fin.sum_univ_eq_sum_range (spatialTolerance ε)]
  have he (j : ℕ) : spatialTolerance ε j = ε*(1+(j:ℝ))⁻¹^2 := by
    rw [spatialTolerance,inv_pow,div_eq_mul_inv]
  simp_rw [he,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (invSquare_partial_sum l) hε).trans_eq (by ring)

theorem spatialSharpness_pos {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) (j : ℕ) :
    0 < spatialSharpness b ε j :=
  div_pos (mul_pos (by norm_num) hb) (spatialTolerance_pos hε j)

theorem fit_log_le_tolerance {b ε d : ℝ} (hb : 1 ≤ b) (hε : 0 < ε) (hd : d ≤ b) (j : ℕ) :
    d/spatialSharpness b ε j ≤ spatialTolerance ε j := by
  refine (div_le_iff₀ (spatialSharpness_pos (by linarith) hε j)).mpr ?_
  have hεj := (spatialTolerance_pos hε j).ne'
  rw [spatialSharpness]
  rw [show spatialTolerance ε j*(20*b/spatialTolerance ε j) = 20*b by field_simp]
  linarith

theorem fit_exp_le_tolerance {b ε : ℝ} (hb : 1 ≤ b) (hε : 0 < ε) (j : ℕ) :
    Real.exp (-(0.05*spatialSharpness b ε j)) ≤ spatialTolerance ε j := by
  let e := spatialTolerance ε j
  have he : 0 < e := spatialTolerance_pos hε j
  have hm : Real.exp (b/e) ≥ 1/e := by
    have hd : 1/e ≤ b/e := div_le_div_of_nonneg_right hb he.le
    exact hd.trans (by linarith [Real.add_one_le_exp (b/e)])
  have hc : 0.05*spatialSharpness b ε j = b/e := by rw [spatialSharpness]; change _ = _ / e; ring
  rw [hc,Real.exp_neg]
  exact ((inv_le_inv₀ (Real.exp_pos (b/e)) (one_div_pos.mpr he)).mpr hm).trans_eq (by rw [one_div,inv_inv])

theorem fit_fisher_coefficient_le {b ε r K B : ℝ} (hb : 1 ≤ b) (hε : 0 < ε) (hε₀ : ε ≤ 1)
    (hr : 1 ≤ r) (hK : 0 ≤ K) (hbK : b ≤ K*r) {N : ℕ}
    (hN : Real.log (1+(N:ℝ)) ≤ b) (j : ℕ) :
    16*(N:ℝ)*B^2*Real.exp (-(0.05*spatialSharpness b ε j))+(17/4)*(spatialSharpness b ε j)^2 ≤
      (16*B^2+(17/4)*(20*K/ε)^2)*r^2*(1+j:ℝ)^4 := by
  let e := spatialTolerance ε j
  have he : 0 < e := spatialTolerance_pos hε j
  have he₁ : e ≤ 1 := (spatialTolerance_le hε.le j).trans hε₀
  have hb₀ : 0 ≤ b := by linarith
  have hc : 0.05*spatialSharpness b ε j = b/e := by rw [spatialSharpness]; change _ = _ / e; ring
  have hdec : (N:ℝ)*Real.exp (-b/e) ≤ 1 := by
    have hba : b ≤ b/e := (le_div_iff₀ he).mpr (by
      nlinarith only [mul_nonneg hb₀ (sub_nonneg.mpr he₁)])
    have hh : (N:ℝ) ≤ Real.exp (b/e) := by
      have hh := Real.exp_le_exp.mpr (hN.trans hba)
      rw [Real.exp_log (by positivity)] at hh
      linarith
    rw [neg_div,Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr hh
  have hΛ : spatialSharpness b ε j ≤ (20*K/ε)*r*(1+j:ℝ)^2 := by
    rw [spatialSharpness, spatialTolerance,div_div_eq_mul_div]
    have h : 20*b*(1+j:ℝ)^2 ≤ 20*(K*r)*(1+j:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbK (by norm_num)) (sq_nonneg _)
    exact (div_le_div_of_nonneg_right h hε.le).trans_eq (by ring)
  have hΛ₂ := pow_le_pow_left₀ (spatialSharpness_pos (by linarith) hε j).le hΛ 2
  have hj : 1 ≤ (1+j:ℝ) := le_add_of_nonneg_right (by positivity)
  have hm : 1 ≤ r^2*(1+j:ℝ)^4 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hr) (one_le_pow₀ hj)
  have hmain : 16*(N:ℝ)*B^2*Real.exp (-(0.05*spatialSharpness b ε j)) ≤
      16*B^2*r^2*(1+j:ℝ)^4 := by
    rw [hc,← neg_div]
    have h := mul_le_mul_of_nonneg_left (hdec.trans hm) (by positivity : 0 ≤ 16*B^2)
    convert h using 1 <;> ring
  refine (add_le_add hmain (mul_le_mul_of_nonneg_left hΛ₂ (by norm_num : 0 ≤ (17/4:ℝ)))).trans_eq ?_
  ring

end Bost.LocallyCompact
