module

public import Bost.LocallyCompact.HaarTimedWordBounds
public import Bost.LocallyCompact.HaarRowRate

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Bost.LocallyCompact

theorem degree_factor_le {n : ℝ} (hn : 1 ≤ n) {k m : ℕ} (hk : k ≤ m+3) :
    (1+(k:ℝ)/n)^((k:ℝ)/4) ≤ (8:ℝ)^(m+1)*(1+(m:ℝ)/n)^((m:ℝ)/4) := by
  let A := 1+(m:ℝ)/n
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hAr : 0 < A := zero_lt_one.trans_le hA
  have hkm : (k:ℝ) ≤ (m:ℝ)+3 := by exact_mod_cast hk
  have hkn : 1+(k:ℝ)/n ≤ 4*A := by
    dsimp only [A]
    have hh := div_le_div_of_nonneg_right hkm hn₀.le
    rw [add_div] at hh
    have h : (3:ℝ)/n ≤ 3 := (div_le_iff₀ hn₀).mpr (by linarith)
    linarith [show 0 ≤ (m:ℝ)/n by positivity]
  have hpow : A^(3/4:ℝ) ≤ (2:ℝ)^m := by
    have hm (j : ℕ) : 1+(j:ℝ) ≤ (2:ℝ)^j := by
      induction j with
      | zero => norm_num
      | succ j ih =>
        rw [Nat.cast_succ,pow_succ]
        linarith [show (0:ℝ) ≤ j by positivity]
    have hden : A ≤ 1+(m:ℝ) := by dsimp only [A]; linarith [div_le_self (by positivity : (0:ℝ) ≤ m) hn]
    calc
      _ ≤ A^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
      _ = A := Real.rpow_one _
      _ ≤ _ := hden.trans (hm m)
  have hbase : (1+(k:ℝ)/n)^((k:ℝ)/4) ≤ (4*A)^(((m:ℝ)+3)/4) := by
    refine (Real.rpow_le_rpow (by positivity) hkn (by positivity)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hAr.le,
    show ((m:ℝ)+3)/4 = (m:ℝ)/4+3/4 by ring,Real.rpow_add hAr] at hbase
  have h₄ : (4:ℝ)^((m:ℝ)/4+3/4) ≤ (4:ℝ)^(m+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith [show (0:ℝ) ≤ m by positivity])
  calc
    _ ≤ _ := hbase
    _ ≤ (4:ℝ)^(m+1)*(A^((m:ℝ)/4)*(2:ℝ)^m) :=
      mul_le_mul h₄ (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity) (by positivity)
    _ ≤ (8:ℝ)^(m+1)*A^((m:ℝ)/4) := by
      rw [show (8:ℝ) = 4*2 by norm_num,mul_pow]
      have hh : (2:ℝ)^m ≤ (2:ℝ)^(m+1) := by rw [pow_succ]; linarith [show 0 ≤ (2:ℝ)^m by positivity]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
        (Real.rpow_nonneg hAr.le _)) (by positivity)).trans_eq (by ring)

theorem degree_factor_four_le {n : ℝ} (hn : 1 ≤ n) {k m : ℕ} (hk : k ≤ m+4) :
    (1+(k:ℝ)/n)^((k:ℝ)/4) ≤ (16:ℝ)^(m+1)*(1+(m:ℝ)/n)^((m:ℝ)/4) := by
  let A := 1+(m:ℝ)/n
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hkm : (k:ℝ) ≤ (m:ℝ)+4 := by exact_mod_cast hk
  have hkn : 1+(k:ℝ)/n ≤ 5*A := by
    dsimp only [A]
    have h := div_le_div_of_nonneg_right hkm hn₀.le
    rw [add_div] at h
    have h4 : (4:ℝ)/n ≤ 4 := (div_le_iff₀ hn₀).mpr (by linarith)
    linarith [show 0 ≤ (m:ℝ)/n by positivity]
  have hbase : (1+(k:ℝ)/n)^((k:ℝ)/4) ≤ (5*A)^((m:ℝ)/4+1) := by
    refine (Real.rpow_le_rpow (by positivity) hkn (by positivity)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) hAp.le,Real.rpow_add hAp,Real.rpow_one] at hbase
  have hpow : (5:ℝ)^((m:ℝ)/4+1) ≤ (5:ℝ)^(m+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hpoly : A ≤ (2:ℝ)^m := by
    have ha : A ≤ 1+(m:ℝ) := by dsimp only [A]; linarith [div_le_self (by positivity : 0 ≤ (m:ℝ)) hn]
    have hm : (m:ℝ)+1 ≤ (2:ℝ)^m := by
      exact_mod_cast Nat.lt_two_pow_self (n := m)
    linarith
  calc
    _ ≤ _ := hbase
    _ ≤ 5^(m+1)*(A^((m:ℝ)/4)*2^m) :=
      mul_le_mul hpow (mul_le_mul_of_nonneg_left hpoly (by positivity)) (by positivity) (by positivity)
    _ ≤ 16^(m+1)*A^((m:ℝ)/4) := by
      have h₂ : (2:ℝ)^m ≤ 2^(m+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hg : (5:ℝ)^(m+1)*2^m ≤ (16:ℝ)^(m+1) := by
        refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      calc
        _ = (5^(m+1)*2^m)*A^((m:ℝ)/4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hg (by positivity)

theorem factorial_degree_rate {c n : ℝ} (hc : 0 ≤ c) (hn : 0 < n) (m : ℕ) :
    (c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m/(m.factorial:ℝ) ≤ rowRate (Real.exp 1*c) n m := by
  by_cases hm : m = 0
  · simp [hm,rowRate]
  have hmp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hfac : 0 < (m.factorial:ℝ) := by exact_mod_cast m.factorial_pos
  have hb := Real.pow_div_factorial_le_exp (x := (m:ℝ)) hmp.le m
  have h := (div_le_iff₀ hfac).mp hb
  let a := c*n*(1+(m:ℝ)/n)^(1/4:ℝ)
  change a^m/(m.factorial:ℝ) ≤ _
  have hr : rowRate (Real.exp 1*c) n m = (Real.exp 1*a/(m:ℝ))^m := by
    unfold rowRate a
    congr 1
    ring
  rw [hr,div_pow,mul_pow (Real.exp 1),Real.exp_one_pow]
  apply (div_le_div_iff₀ hfac (by positivity)).mpr
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ a^m by dsimp only [a]; positivity)
  exact he.trans_eq (by ring)

namespace HaarWords

variable {𝕜 G R T : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing R] [NormOneClass R] [NormedSpace 𝕜 R] [NormedSpace ℝ R] [CompleteSpace R]
  [MeasurableSpace T] (τ : Measure T) [IsFiniteMeasure τ]
  (α : IsometricAction 𝕜 G R) [α.StronglyContinuous]
  (ν : Measure (HaarLabel G)) [SigmaFinite ν]

omit [CompleteSpace R] in
theorem timedWord_rate {p : HaarLabel G → R} (hp : StronglyMeasurable p)
    (ell : G → ℝ) (hell : Measurable ell) (a : ℝ)
    (hm : Integrable (fun x => Real.exp (a*ell (HaarLabel.groupValue x))*‖p x‖) ν)
    {M n c B T₀ : ℝ} (hM : 0 ≤ M) (hn : 0 < n) (hc : 0 ≤ c) (hB : 0 ≤ B) (hT : 0 ≤ T₀)
    (hM' : (∫ x, Real.exp (a*ell (HaarLabel.groupValue x))*‖p x‖ ∂ν) ≤ M)
    (m : ℕ) (htime : τ.real Set.univ ≤ T₀^m/(m.factorial:ℝ))
    (z : (Fin (m+1) → HaarLabel G) × T → ℝ)
    (hz : AEStronglyMeasurable z ((wordMeasure ν (m+1)).prod τ))
    (hbound : ∀ᵐ u ∂(wordMeasure ν (m+1)).prod τ,
      |z u| ≤ B*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*totalLength ell (m+1) u.1)) :
    let F := fun u => z u • wordCoeff α p (m+1) u.1
    Integrable F ((wordMeasure ν (m+1)).prod τ) ∧
      (∫ u, ‖F u‖ ∂(wordMeasure ν (m+1)).prod τ) ≤
        (B*M)*rowRate (Real.exp 1*(c*T₀*M)) n m := by
  dsimp only
  let Z := c*n*(1+(m:ℝ)/n)^(1/4:ℝ)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have h := timedWord_integrable_and_bound τ α ν hp ell hell a hm (m+1) z hz (fun _ => B*Z^m)
    (integrable_const _) hbound
  refine ⟨h.1,h.2.trans ?_⟩
  have hmoment : (∫ u, ‖Real.exp (a*totalLength ell (m+1) u) • wordCoeff α p (m+1) u‖
      ∂wordMeasure ν (m+1)) ≤ M^(m+1) := by
    have hword := integrable_weighted_word α p ν hp ell hell a hm (m+1)
    have ho := ofReal_integral_norm_eq_lintegral_enorm hword
    have hbase := ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ fun _ => by positivity)
    have hh := lintegral_weighted_word_le α p ν hp ell hell a (m+1)
    rw [← ho,← hbase,← ENNReal.ofReal_pow (integral_nonneg (fun _ => by positivity))] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      (hh.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (integral_nonneg (fun _ => by positivity)) hM' _)))
  rw [integral_const,smul_eq_mul]
  calc
    _ ≤ M^(m+1)*((T₀^m/m.factorial)*(B*Z^m)) :=
      mul_le_mul hmoment (mul_le_mul_of_nonneg_right htime (mul_nonneg hB (pow_nonneg hZ _)))
        (by positivity) (by positivity)
    _ = (B*M)*((c*T₀*M*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m/(m.factorial:ℝ)) := by
      rw [div_mul_eq_mul_div,pow_succ, mul_assoc]
      dsimp only [Z]
      rw [mul_pow,mul_pow,mul_pow,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_degree_rate (by positivity) hn m) (mul_nonneg hB hM)

end HaarWords

end Bost.LocallyCompact
