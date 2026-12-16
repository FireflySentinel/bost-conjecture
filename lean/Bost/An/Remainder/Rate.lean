import Bost.An.Rows.Scale

/-! # Summability at fixed scale, for arbitrary exponential factors -/
noncomputable section
open Filter Topology
namespace Bost.An.Rows

private theorem root_estimate (K ζ : ℝ) (n m : ℕ) (hK : 1 ≤ K) (hζ : 0 < ζ)
    (hn : 1 ≤ n) (hm : 0 < m) :
    rowTerm K ζ n m ≤ (Real.exp 1 * (K*ζ) *
      (((n:ℝ)/m)^(1/4:ℝ) * Real.sqrt ((n:ℝ)/m+1)))^m := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = n / m := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hnx : (n : ℝ) = x * m := by rw [hx]; field_simp
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ,
      b = Real.exp 1 * (K * ζ) * (x ^ (3 / 4 : ℝ) * Real.sqrt (1 + 1 / x)) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hbdef]; positivity
  have h1 : rowTerm K ζ n m ≤ b ^ m := by
    have e1 : rowTerm K ζ n m
        = (K * ζ * Lk n m * (1 + m / n) ^ (1 / 4 : ℝ)) ^ m / m.factorial := by
      unfold rowTerm
      have h0 : (0 : ℝ) ≤ 1 + m / n := by positivity
      have : (1 + (m : ℝ) / n) ^ ((m : ℝ) / 4) = ((1 + (m : ℝ) / n) ^ (1 / 4 : ℝ)) ^ m := by
        rw [← Real.rpow_mul_natCast h0]; ring_nf
      rw [this, mul_pow (K * ζ * Lk n m), mul_pow (K * ζ)]
      ring
    have e2 : K * ζ * Lk n m * (1 + m / n) ^ (1 / 4 : ℝ) * Real.exp 1 = b * m := by
      have hw : 1 + (m : ℝ) / n = 1 + 1 / x := by rw [hx]; field_simp
      have hs : (1 + 1 / x) ^ (1 / 4 : ℝ) * (1 + 1 / x) ^ (1 / 4 : ℝ) = Real.sqrt (1 + 1 / x) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
      have hp : (n : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) * m := by
        rw [hnx, Real.mul_rpow hx0.le hm0.le, mul_assoc, ← Real.rpow_add hm0]; norm_num
      unfold Lk
      rw [hbdef, hw, ← hs]
      calc _ = (K * ζ) * ((n : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) *
            ((1 + 1 / x) ^ (1 / 4 : ℝ) * (1 + 1 / x) ^ (1 / 4 : ℝ)) * Real.exp 1 := by ring
        _ = _ := by rw [hp]; ring
    have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    rw [e1, div_le_iff₀ hfac]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = K * ζ * Lk n m * (1 + m / n) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
    rw [← hy] at e2 ⊢
    have h3 : (m : ℝ) ^ m ≤ Real.exp m * m.factorial := by
      have := Real.pow_div_factorial_le_exp (x := (m : ℝ)) hm0.le m
      rwa [div_le_iff₀ hfac] at this
    have h4 : y ^ m * Real.exp m = b ^ m * (m : ℝ) ^ m := by
      rw [← mul_pow b, ← e2, mul_pow, Real.exp_one_pow]
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos m)
    rw [h4, mul_assoc, mul_comm (m.factorial : ℝ)]
    exact mul_le_mul_of_nonneg_left h3 (pow_nonneg hb0 m)
  have he : x^(3/4:ℝ) * Real.sqrt (1+1/x) = x^(1/4:ℝ) * Real.sqrt (x+1) := by
    rw [show x+1 = x*(1+1/x) by field_simp,Real.sqrt_mul hx0.le,← mul_assoc,
      Real.sqrt_eq_rpow x,← Real.rpow_add hx0]
    norm_num
  rw [hbdef,he,hx] at h1
  exact h1

theorem fixed_rate_sum (K ζ : ℝ) (n : ℕ) (hK : 1 ≤ K) (hz : 0 < ζ)
    (hn : 1 ≤ n) : Summable (rowTerm K ζ n) := by
  have hx : Tendsto (fun m : ℕ => (n:ℝ)/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun m : ℕ => Real.exp 1 * (K*ζ) *
      (((n:ℝ)/m)^(1/4:ℝ) * Real.sqrt ((n:ℝ)/m+1))) atTop (𝓝 0) := by
    have hu := hx.rpow_const (p:=(1/4:ℝ)) (Or.inr (by norm_num))
    have hv := (hx.add_const 1).sqrt
    simpa [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] using
      (hu.mul hv).const_mul (Real.exp 1 * (K*ζ))
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) ?_
  filter_upwards [hy.eventually_le_const (by norm_num : (0:ℝ) < 1/2),eventually_gt_atTop 0]
    with m hm hm'
  rw [Real.norm_of_nonneg (rate_nonneg hK (by positivity) hz _)]
  have := zero_le_one.trans hK
  exact (root_estimate K ζ n m hK hz hn hm').trans (pow_le_pow_left₀ (by positivity) hm _)

namespace Scale
variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε)

theorem rate_weighted {C : ℝ} (hC : 1 ≤ C) :
    Summable fun m => C^(m+1) * d.rate m := by
  have hn : 1 ≤ d.n := by exact_mod_cast d.hn
  have hs := fixed_rate_sum _ _ _ (one_le_mul_of_one_le_of_one_le hC (ratio_one H M)) d.hz hn
  refine (hs.mul_left (C*(d.D*d.D*cap H M))).congr fun m => ?_
  simp only [rate,rowTerm,pow_succ,mul_pow]
  ring

end Scale
end Bost.An.Rows
