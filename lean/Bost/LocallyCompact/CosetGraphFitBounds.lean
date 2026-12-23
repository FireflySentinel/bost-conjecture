module

public import Bost.LocallyCompact.CosetGraphMetric
public import Bost.LocallyCompact.CosetFitScales
public import Bost.LocallyCompact.CosetFittedField

@[expose] public section

noncomputable section
open Set Metric
open scoped Classical

namespace Bost.LocallyCompact

variable {X : Type} [PseudoMetricSpace X]

def cosetChartLogBound (d : ℕ) (r : ℝ) : ℝ := 20*r*(1+Real.log (d:ℝ))

private theorem log_power_with_one_le {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    Real.log (1+((d:ℝ)^m)) ≤ Real.log 2+(m:ℝ)*Real.log (d:ℝ) := by
  have hp : 1 ≤ (d:ℝ)^m := one_le_pow₀ (by exact_mod_cast hd)
  have hh := Real.log_le_log (by positivity : 0 < 1+(d:ℝ)^m)
    (show 1+(d:ℝ)^m ≤ 2*((d:ℝ)^m) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
  exact hh

theorem cosetChart_log_bounds {r : ℝ} (hr : 1 ≤ r) {d : ℕ} (hd : 1 ≤ d)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (hN₄ : ∀ z : X, (ball z (4*r)).ncard ≤ d^⌈4*r⌉₊)
    (hN₆ : ∀ z : X, (ball z (6*r)).ncard ≤ d^⌈6*r⌉₊) (z : X) :
    let b := cosetChartLogBound d r
    1 ≤ b ∧ Real.log (1+((d:ℝ)^⌈4*r⌉₊)) ≤ b ∧
      Real.log (1+(ball z (4*r)).ncard) ≤ b ∧
      Real.log (2*Fintype.card (finiteScoreBall h₄ z)) +
        Real.log (Fintype.card (Option (finiteScoreBall h₆ z))) ≤ b := by
  dsimp only
  let L := Real.log (d:ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hd)
  have hceil₄ : (⌈4*r⌉₊ : ℝ) ≤ 5*r := by linarith [Nat.ceil_lt_add_one (show 0 ≤ 4*r by positivity)]
  have hceil₆ : (⌈6*r⌉₊ : ℝ) ≤ 7*r := by linarith [Nat.ceil_lt_add_one (show 0 ≤ 6*r by positivity)]
  have hlog₂ : Real.log 2 ≤ 1 := by have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2); linarith
  have h₁ : 1 ≤ cosetChartLogBound d r := by
    change 1 ≤ 20*r*(1+L)
    nlinarith only [hr,hL,mul_nonneg (show 0 ≤ r by positivity) hL]
  have h₄' : (Fintype.card (finiteScoreBall h₄ z) : ℝ) ≤ (d:ℝ)^⌈4*r⌉₊ := by
    rw [Fintype.card_coe]
    change ((h₄ z).toFinset.card:ℝ) ≤ _
    rw [← Set.ncard_eq_toFinset_card _ (h₄ z)]
    exact_mod_cast hN₄ z
  have h₆' : (Fintype.card (finiteScoreBall h₆ z) : ℝ) ≤ (d:ℝ)^⌈6*r⌉₊ := by
    rw [Fintype.card_coe]
    change ((h₆ z).toFinset.card:ℝ) ≤ _
    rw [← Set.ncard_eq_toFinset_card _ (h₆ z)]
    exact_mod_cast hN₆ z
  have hpos₄ : 0 < Fintype.card (finiteScoreBall h₄ z) := by
    have hz : z ∈ finiteScoreBall h₄ z := (h₄ z).mem_toFinset.mpr (mem_ball_self (by positivity))
    exact Fintype.card_pos_iff.mpr ⟨⟨z,hz⟩⟩
  have hh₄ : Real.log (2*Fintype.card (finiteScoreBall h₄ z)) ≤ 1+5*r*L := by
    have h := Real.log_le_log (by exact_mod_cast Nat.mul_pos (by norm_num : 0<2) hpos₄)
      (mul_le_mul_of_nonneg_left h₄' (by norm_num : (0:ℝ) ≤ 2))
    rw [Real.log_mul (x := 2) (y := (d:ℝ)^⌈4*r⌉₊) (by norm_num) (by positivity),Real.log_pow] at h
    linarith [mul_le_mul_of_nonneg_right hceil₄ hL]
  have hh₆ : Real.log (Fintype.card (Option (finiteScoreBall h₆ z))) ≤ 1+7*r*L := by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,add_comm]
    have h := Real.log_le_log (show 0 < 1+(Fintype.card (finiteScoreBall h₆ z):ℝ) by positivity)
      (add_le_add_right h₆' 1)
    exact h.trans ((log_power_with_one_le hd _).trans (by linarith [mul_le_mul_of_nonneg_right hceil₆ hL]))
  have hlog : Real.log (1+((d:ℝ)^⌈4*r⌉₊)) ≤ cosetChartLogBound d r := by
    refine (log_power_with_one_le hd _).trans ?_
    change Real.log 2+_ ≤ 20*r*(1+L)
    nlinarith only [hr,hlog₂,mul_le_mul_of_nonneg_right hceil₄ hL,
      mul_nonneg (show 0 ≤ r by positivity) hL]
  refine ⟨h₁,hlog,?_,?_⟩
  · exact (Real.log_le_log (by positivity)
      (add_le_add_right (by exact_mod_cast hN₄ z : ((ball z (4*r)).ncard:ℝ) ≤ (d:ℝ)^⌈4*r⌉₊) 1)).trans hlog
  · change _ ≤ 20*r*(1+L)
    nlinarith only [hh₄,hh₆,hr,mul_nonneg (show 0 ≤ r by positivity) hL]

end Bost.LocallyCompact
