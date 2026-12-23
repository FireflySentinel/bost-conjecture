module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Set Filter Topology Asymptotics

namespace Bost.LieQuotient.Gleason

variable {𝔸 : Type*} [NormedRing 𝔸]

theorem norm_pow_sub_one_le {x : 𝔸} {c : ℝ} (h : ‖x - 1‖ ≤ c) (k : ℕ) :
    ‖x ^ k - 1‖ ≤ Real.exp (k * c) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : x ^ (k + 1) - 1 = (x ^ k - 1) * (x - 1) + (x ^ k - 1) + (x - 1) := by
      rw [pow_succ]; noncomm_ring
    have hD := norm_nonneg (x ^ k - 1)
    have hx := norm_nonneg (x - 1)
    calc ‖x ^ (k + 1) - 1‖ ≤ ‖x ^ k - 1‖ * ‖x - 1‖ + ‖x ^ k - 1‖ + ‖x - 1‖ := by
          rw [e]
          linarith [norm_add_le ((x ^ k - 1) * (x - 1) + (x ^ k - 1)) (x - 1),
            norm_add_le ((x ^ k - 1) * (x - 1)) (x ^ k - 1), norm_mul_le (x ^ k - 1) (x - 1)]
      _ = (‖x ^ k - 1‖ + 1) * (‖x - 1‖ + 1) - 1 := by ring
      _ ≤ Real.exp (k * c) * Real.exp c - 1 := by
          have h1 : ‖x ^ k - 1‖ + 1 ≤ Real.exp (k * c) := by linarith
          have h2 : ‖x - 1‖ + 1 ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
          have := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
          linarith
      _ = Real.exp ((k + 1 : ℕ) * c) - 1 := by
          rw [← Real.exp_add]; push_cast; ring_nf

theorem norm_pow_sub_pow_le {X Y : 𝔸} {K ε : ℝ} (n : ℕ)
    (hX : ∀ k ≤ n, ‖X ^ k‖ ≤ K) (hY : ∀ k ≤ n, ‖Y ^ k‖ ≤ K) (hXY : ‖X - Y‖ ≤ ε) :
    ‖X ^ n - Y ^ n‖ ≤ n * (K * ε * K) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hX 0 (Nat.zero_le _))
  have hε : 0 ≤ ε := (norm_nonneg _).trans hXY
  have key : ∀ m j, j + m ≤ n → ‖X ^ j * (X ^ m - Y ^ m)‖ ≤ m * (K * ε * K) := by
    intro m
    induction m with
    | zero => intro j _; simp
    | succ m ih =>
      intro j hjm
      have e : X ^ j * (X ^ (m + 1) - Y ^ (m + 1)) =
          X ^ (j + 1) * (X ^ m - Y ^ m) + X ^ j * (X - Y) * Y ^ m := by
        rw [pow_succ' X m, pow_succ' Y m, pow_succ X j]
        simp only [mul_sub, sub_mul, mul_assoc]
        abel
      rw [e]
      calc _ ≤ ‖X ^ (j + 1) * (X ^ m - Y ^ m)‖ + ‖X ^ j * (X - Y) * Y ^ m‖ := norm_add_le _ _
        _ ≤ m * (K * ε * K) + K * ε * K :=
          add_le_add (ih (j + 1) (by omega)) (norm_mul₃_le.trans
            (mul_le_mul (mul_le_mul (hX j (by omega)) hXY (norm_nonneg _) hK)
              (hY m (by omega)) (norm_nonneg _) (mul_nonneg hK hε)))
        _ = (m + 1 : ℕ) * (K * ε * K) := by push_cast; ring
  simpa using key n 0 (by omega)

variable [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem tendsto_exp_mul_exp_pow (a b : 𝔸) :
    Tendsto (fun n : ℕ => (NormedSpace.exp ((n : ℝ)⁻¹ • a) * NormedSpace.exp ((n : ℝ)⁻¹ • b)) ^ n)
      atTop (𝓝 (NormedSpace.exp (a + b))) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hf : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • a) * NormedSpace.exp (s • b))
      (a + b) 0 := by
    simpa [NormedSpace.exp_zero] using
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) a 0).fun_mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) b 0)
  have hg : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (a + b))) (a + b) 0 := by
    simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℝ) (a + b) 0
  have hk : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  obtain ⟨Cf, hCf0, hCf⟩ := (hf.isBigO_sub.comp_tendsto hk).exists_pos
  obtain ⟨Cg, hCg0, hCg⟩ := (hg.isBigO_sub.comp_tendsto hk).exists_pos
  have hlo := (hasDerivAt_iff_isLittleO.1 (hf.sub hg)).comp_tendsto hk
  have hK : 0 < ‖(1 : 𝔸)‖ + Real.exp Cf + Real.exp Cg := by positivity
  have hmain : Tendsto (fun n : ℕ =>
      (NormedSpace.exp ((n : ℝ)⁻¹ • a) * NormedSpace.exp ((n : ℝ)⁻¹ • b)) ^ n -
        NormedSpace.exp ((n : ℝ)⁻¹ • (a + b)) ^ n) atTop (𝓝 0) := by
    refine (isLittleO_one_iff (F := ℝ)).1 (isLittleO_iff.2 fun c hc => ?_)
    set K := ‖(1 : 𝔸)‖ + Real.exp Cf + Real.exp Cg with hKdef
    filter_upwards [hCf.bound, hCg.bound, isLittleO_iff.1 hlo (show 0 < c / (K * K) by positivity),
      eventually_ge_atTop 1] with n h1 h2 h3 hn
    simp only [Function.comp_apply, zero_smul, NormedSpace.exp_zero, mul_one, sub_zero, sub_self,
      smul_zero, norm_inv, Real.norm_natCast, Pi.sub_apply] at h1 h2 h3
    rw [norm_one, mul_one]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hpow : ∀ (z : 𝔸) (C : ℝ), 0 < C → ‖z - 1‖ ≤ C * (n : ℝ)⁻¹ →
        ∀ k ≤ n, ‖z ^ k‖ ≤ ‖(1 : 𝔸)‖ + Real.exp C := by
      intro z C hC hz k hk
      have e1 := norm_pow_sub_one_le hz k
      have e2 : (k : ℝ) * (C * (n : ℝ)⁻¹) ≤ C := by
        rw [mul_comm C, ← mul_assoc, ← div_eq_mul_inv]
        exact mul_le_of_le_one_left hC.le (div_le_one_of_le₀ (by exact_mod_cast hk) hn0.le)
      have e3 := Real.exp_le_exp.2 e2
      calc ‖z ^ k‖ = ‖(z ^ k - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖z ^ k - 1‖ + ‖(1 : 𝔸)‖ := norm_add_le _ _
        _ ≤ ‖(1 : 𝔸)‖ + Real.exp C := by linarith
    have key := norm_pow_sub_pow_le n (K := K)
      (fun k hk => (hpow _ Cf hCf0 h1 k hk).trans (by rw [hKdef]; linarith [Real.exp_pos Cg]))
      (fun k hk => (hpow _ Cg hCg0 h2 k hk).trans (by rw [hKdef]; linarith [Real.exp_pos Cf])) h3
    refine key.trans (le_of_eq ?_)
    field_simp
  have hY : ∀ n : ℕ, 1 ≤ n → NormedSpace.exp ((n : ℝ)⁻¹ • (a + b)) ^ n = NormedSpace.exp (a + b) := by
    intro n hn
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega)), one_smul]
  have h := hmain.add_const (NormedSpace.exp (a + b))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hY n hn, sub_add_cancel]

theorem eq_of_exp_smul_eventuallyEq {a b : 𝔸}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), NormedSpace.exp (t • a) = NormedSpace.exp (t • b)) : a = b := by
  have ha := hasDerivAt_exp_smul_const' (𝕂 := ℝ) a 0
  have hb := hasDerivAt_exp_smul_const' (𝕂 := ℝ) b 0
  rw [zero_smul, NormedSpace.exp_zero, mul_one] at ha hb
  exact ha.unique (hb.congr_of_eventuallyEq h)

theorem exists_eq_exp_smul (M : ℝ → 𝔸) (hM : Continuous M) (h0 : M 0 = 1)
    (hadd : ∀ s t, M (s + t) = M s * M t) : ∃ a : 𝔸, ∀ t : ℝ, M t = NormedSpace.exp (t • a) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  obtain ⟨η, hη, hηM⟩ := Metric.continuousAt_iff.1 (hM.continuousAt (x := (0 : ℝ)))
    (1 / 2 : ℝ) (by norm_num)
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < η := ⟨η / 2, by positivity, by linarith⟩
  have hint : ∀ u v : ℝ, IntervalIntegrable M MeasureTheory.volume u v :=
    fun u v => hM.intervalIntegrable u v
  have hsmall : ∀ s ∈ Set.uIoc 0 δ, ‖1 - M s‖ ≤ 1 / 2 := by
    intro s hs
    rw [Set.uIoc_of_le hδ.le] at hs
    have hs' : dist s 0 < η := by
      rw [Real.dist_0_eq_abs, abs_of_pos hs.1]; linarith [hs.2]
    have := hηM hs'
    rw [dist_eq_norm, h0, norm_sub_rev] at this
    exact this.le
  have hT : ‖δ⁻¹ • ∫ s in (0 : ℝ)..δ, (1 - M s)‖ < 1 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hsmall
    rw [sub_zero, abs_of_pos hδ] at h1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ]
    calc δ⁻¹ * ‖∫ s in (0 : ℝ)..δ, (1 - M s)‖ ≤ δ⁻¹ * (1 / 2 * δ) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hδ.le)
      _ = 1 / 2 := by rw [mul_left_comm, inv_mul_cancel₀ hδ.ne', mul_one]
      _ < 1 := by norm_num
  have hTA : 1 - δ⁻¹ • ∫ s in (0 : ℝ)..δ, (1 - M s) = δ⁻¹ • ∫ s in (0 : ℝ)..δ, M s := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint 0 δ),
      intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ hδ.ne',
      one_smul, sub_sub_cancel]
  obtain ⟨u, hu⟩ : ∃ u : 𝔸ˣ, (u : 𝔸) = δ⁻¹ • ∫ s in (0 : ℝ)..δ, M s :=
    ⟨Units.oneSub _ hT, hTA⟩
  obtain ⟨B, hAB⟩ : ∃ B : 𝔸, (∫ s in (0 : ℝ)..δ, M s) * B = 1 :=
    ⟨δ⁻¹ • (↑u⁻¹ : 𝔸), by rw [mul_smul_comm, ← smul_mul_assoc, ← hu, Units.mul_inv]⟩
  have hshift : ∀ t, M t * (∫ s in (0 : ℝ)..δ, M s) =
      (∫ s in (0 : ℝ)..(t + δ), M s) - ∫ s in (0 : ℝ)..t, M s := by
    intro t
    have h1 := (ContinuousLinearMap.mul ℝ 𝔸 (M t)).intervalIntegral_comp_comm (hint 0 δ)
    simp only [ContinuousLinearMap.mul_apply'] at h1
    rw [← h1, intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
    simp_rw [← hadd]
    rw [intervalIntegral.integral_comp_add_left M t, add_zero]
  have hG : ∀ x, HasDerivAt (fun v => ∫ s in (0 : ℝ)..v, M s) (M x) x :=
    fun x => (hM.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hMd : ∀ t, HasDerivAt M (M t * ((M δ - 1) * B)) t := by
    intro t
    have h1 : HasDerivAt (fun x => ((∫ s in (0 : ℝ)..(x + δ), M s) - ∫ s in (0 : ℝ)..x, M s) * B)
        ((M (t + δ) - M t) * B) t :=
      (((hG (t + δ)).comp_add_const t δ).sub (hG t)).mul_const B
    have h2 : (fun x => ((∫ s in (0 : ℝ)..(x + δ), M s) - ∫ s in (0 : ℝ)..x, M s) * B) = M := by
      funext x
      rw [← hshift x, mul_assoc, hAB, mul_one]
    rw [h2] at h1
    convert h1 using 1
    rw [hadd, ← mul_assoc, mul_sub, mul_one]
  refine ⟨(M δ - 1) * B, fun t => ?_⟩
  set a := (M δ - 1) * B
  clear_value a
  have hg : ∀ t, HasDerivAt (fun t => M t * NormedSpace.exp (t • -a)) 0 t := by
    intro t
    have := (hMd t).fun_mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-a) t)
    convert this using 1
    rw [neg_mul, mul_neg, ← mul_assoc, add_neg_cancel]
  have hconst : M t * NormedSpace.exp (t • -a) = 1 := by
    have := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) t 0
    simp only [h0, zero_smul, NormedSpace.exp_zero, mul_one] at this
    exact this
  have hc : Commute (t • -a) (t • a) := ((Commute.refl a).neg_left.smul_left t).smul_right t
  calc M t = M t * NormedSpace.exp (t • -a + t • a) := by
        rw [smul_neg, neg_add_cancel, NormedSpace.exp_zero, mul_one]
    _ = M t * NormedSpace.exp (t • -a) * NormedSpace.exp (t • a) := by
        rw [NormedSpace.exp_add_of_commute hc, mul_assoc]
    _ = NormedSpace.exp (t • a) := by rw [hconst, one_mul]

end Bost.LieQuotient.Gleason
