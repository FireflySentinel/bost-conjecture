module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace Bost.LocallyCompact

def rowRate (c n : ℝ) (m : ℕ) : ℝ := (c * (n/m) * (1+(m:ℝ)/n)^(1/4 : ℝ))^m

private theorem rowRate_nonneg {c n : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (m : ℕ) :
    0 ≤ rowRate c n m := by unfold rowRate; positivity

theorem rowRate_low {c n : ℝ} (hc : 0 ≤ c) (hn : 0 < n) (m : ℕ) (hm : (m : ℝ) ≤ n) :
    rowRate c n m ≤ (2*c*n)^m / m.factorial := by
  by_cases h0 : m = 0
  · simp [h0, rowRate]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hbase : (1+(m:ℝ)/n)^(1/4 : ℝ) ≤ 2 := by
    have h1 : 1 + (m : ℝ)/n ≤ 2 := by linarith [(div_le_one hn).mpr hm]
    calc
      _ ≤ (2:ℝ) ^ (1/4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ ≤ (2:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have hmfac : (m.factorial : ℝ) ≤ (m:ℝ)^m := by exact_mod_cast Nat.factorial_le_pow m
  have hM : 0 ≤ 2*c*n := by positivity
  calc
    rowRate c n m ≤ ((2*c*n)/(m:ℝ))^m := by
      unfold rowRate
      apply pow_le_pow_left₀ (by positivity)
      rw [show (2*c*n)/(m:ℝ) = c*(n/m)*2 by ring]
      exact mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = (2*c*n)^m/(m:ℝ)^m := div_pow _ _ _
    _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hM _) (by exact_mod_cast Nat.factorial_pos m) hmfac

theorem rowRate_high {c n : ℝ} (hc : 0 ≤ c) (hn : 0 < n) (m : ℕ) (hm : n ≤ (m : ℝ)) :
    rowRate c n m ≤ (2*c * (n/m)^(3/4 : ℝ))^m := by
  let r := n/(m:ℝ)
  have hm0 : (0 : ℝ) < m := hn.trans_le hm
  have hr : 0 < r := div_pos hn hm0
  have hr₁ : r ≤ 1 := (div_le_one hm0).mpr hm
  have ht : 1+(m:ℝ)/n = (1+r)/r := by dsimp [r]; field_simp; ring
  have he : r*((1+r)/r)^(1/4:ℝ) = r^(3/4:ℝ)*(1+r)^(1/4:ℝ) := by
    rw [Real.div_rpow (by positivity) hr.le]
    have hR : r^(1/4:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    field_simp
    rw [← Real.rpow_add hr]
    norm_num
  have hbase : (1+r)^(1/4 : ℝ) ≤ 2 := by
    calc
      _ ≤ (2:ℝ)^(1/4:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  unfold rowRate
  apply pow_le_pow_left₀ (by positivity)
  rw [ht, show n/(m:ℝ)=r from rfl, mul_assoc, he]
  calc
    _ ≤ c*(r^(3/4:ℝ)*2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hr.le _)) hc
    _ = _ := by ring

private theorem rowRate_geometric {c n : ℝ} (hc : 0 ≤ c) (hc' : 2*c ≤ 1/2) (hn : 0 < n)
    (m : ℕ) (hm : n ≤ (m : ℝ)) : rowRate c n m ≤ (1/2 : ℝ)^m := by
  have hpos : (0 : ℝ) < m := hn.trans_le hm
  have hnon : 0 ≤ n/(m:ℝ) := by positivity
  have hle : (n/(m:ℝ))^(3/4:ℝ) ≤ 1 := by
    simpa using Real.rpow_le_rpow hnon ((div_le_one hpos).mpr hm) (show 0 ≤ (3/4:ℝ) by norm_num)
  have h : 2*c*(n/(m:ℝ))^(3/4:ℝ) ≤ 1/2 :=
    (mul_le_of_le_one_right (by positivity) hle).trans hc'
  exact (rowRate_high hc hn m hm).trans (pow_le_pow_left₀ (by positivity) h m)

theorem summable_rowRate {c n : ℝ} (hc : 0 ≤ c) (hn : 0 < n) : Summable (rowRate c n) := by
  have ht : Tendsto (fun m : ℕ => n/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h : Tendsto (fun m : ℕ => (2*c)*(n/(m:ℝ))^(3/4:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0),mul_zero] using
      (ht.rpow_const (p := 3/4) (Or.inr (by norm_num))).const_mul (2*c)
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)) ?_
  have hn' : ∀ᶠ m : ℕ in atTop, n ≤ (m:ℝ) :=
    (show Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop n)
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ) < 1/2),hn'] with m hm hnm
  rw [Real.norm_of_nonneg (rowRate_nonneg hc hn.le m)]
  exact (rowRate_high hc hn m hnm).trans (pow_le_pow_left₀ (by positivity) hm _)

theorem rowRate_sum {c n : ℝ} (hc : 0 ≤ c) (hc' : 2*c ≤ 1/2) (hn : 0 < n) :
    Summable (rowRate c n) ∧ (∑' m, rowRate c n m) ≤ Real.exp (2*c*n)+2 := by
  have hexp : HasSum (fun m : ℕ => (2*c*n)^m / (m.factorial:ℝ)) (Real.exp (2*c*n)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hgeo : HasSum (fun m : ℕ => (1/2:ℝ)^m) 2 := by
    convert hasSum_geometric_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num) (show (1/2:ℝ)<1 by norm_num) using 1
    norm_num
  have h := hexp.add hgeo
  have hm (m : ℕ) : rowRate c n m ≤ (2*c*n)^m/(m.factorial:ℝ)+(1/2:ℝ)^m := by
    rcases le_total (m:ℝ) n with h₁ | h₂
    · exact (rowRate_low hc hn m h₁).trans (le_add_of_nonneg_right (by positivity))
    · exact (rowRate_geometric hc hc' hn m h₂).trans (le_add_of_nonneg_left (by positivity))
  have hs := Summable.of_nonneg_of_le (rowRate_nonneg hc hn.le) hm h.summable
  exact ⟨hs, (hs.tsum_le_tsum hm h.summable).trans_eq h.tsum_eq⟩

theorem rowRate_tail {c n : ℝ} (hc : 0 ≤ c) (hc' : 2*c ≤ 1/2) (hn : 0 < n) (N : ℕ)
    (hN : n ≤ (N : ℝ)) :
    (∑' m : ℕ, rowRate c n (N+m)) ≤ 2*(1/2:ℝ)^N := by
  have hg := summable_geometric_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num) (show (1/2:ℝ)<1 by norm_num)
  have h (m : ℕ) : rowRate c n (N+m) ≤ (1/2:ℝ)^N * (1/2:ℝ)^m := by
    rw [← pow_add]
    refine rowRate_geometric hc hc' hn _ (hN.trans ?_)
    exact_mod_cast Nat.le_add_right N m
  have hs := Summable.of_nonneg_of_le (fun m => rowRate_nonneg hc hn.le (N+m)) h (hg.mul_left _)
  refine (hs.tsum_le_tsum h (hg.mul_left _)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num [mul_comm]

end Bost.LocallyCompact
