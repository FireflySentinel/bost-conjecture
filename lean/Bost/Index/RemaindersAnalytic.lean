module

public import Bost.An.Grass
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

noncomputable section
open Filter Function Set
open scoped Topology ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr

def majorant (C : ℝ) (d r m : ℕ) : ℝ :=
  C ^ (d + m + 1) * (1 + (d : ℝ) + m) ^ r * (1 + (m : ℝ)) ^ ((3 / 4 : ℝ) * m) / (m.factorial : ℝ)

theorem summable_majorant {C : ℝ} (hC : 0 ≤ C) (d r : ℕ) : Summable (majorant C d r) := by
  unfold majorant
  let D := C ^ (d + 1) * (2 + (d : ℝ)) ^ r
  have hlim : Tendsto (fun m : ℕ => (2 * Real.exp 1 * C) * ((1 : ℝ) / (m : ℝ)) ^ (1 / 4 : ℝ))
      atTop (𝓝 0) := by
    have hratio : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using
      (hratio.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (2 * Real.exp 1 * C)
  have hg : Summable (fun m : ℕ => (m : ℝ) ^ r * (1 / 2 : ℝ) ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one r (by norm_num)
  refine (hg.mul_left D).of_norm_bounded_eventually_nat ?_
  filter_upwards [hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop 1] with m hm hm₁
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm₁
  have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans_le hm'
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
  have hcoeff : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp m :=
    Real.pow_div_factorial_le_exp (x := (m : ℝ)) hm₀.le m
  have he : (1 + (m : ℝ)) ^ ((3 / 4 : ℝ) * m) = ((1 + (m : ℝ)) ^ (3 / 4 : ℝ)) ^ m :=
    Real.rpow_mul_natCast (by positivity) _ _
  have hpoly : (1 + (d : ℝ) + m) ^ r ≤ (2 + (d : ℝ)) ^ r * (m : ℝ) ^ r := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith [mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 1 + (d : ℝ))]
  have hbase : (1 + (m : ℝ)) ^ (3 / 4 : ℝ) / (m : ℝ) ≤ 2 * ((1 : ℝ) / (m : ℝ)) ^ (1 / 4 : ℝ) := by
    have h2 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 4 : ℝ) ≤ 1)
    have hpow : (m : ℝ) ^ (3 / 4 : ℝ) / (m : ℝ) = (1 / (m : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [one_div, Real.inv_rpow hm₀.le, ← Real.rpow_neg hm₀.le]
      conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_sub hm₀]
      norm_num
    calc
      _ ≤ (2 * (m : ℝ)) ^ (3 / 4 : ℝ) / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ hm₀.le
        apply Real.rpow_le_rpow (by positivity) (by linarith)
        norm_num
      _ = (2 : ℝ) ^ (3 / 4 : ℝ) * ((1 : ℝ) / (m : ℝ)) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm₀.le, mul_div_assoc, hpow]
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
  have hgeom : (C * ((1 + (m : ℝ)) ^ (3 / 4 : ℝ) / (m : ℝ)) * Real.exp 1) ^ m ≤ (1 / 2 : ℝ) ^ m := by
    apply pow_le_pow_left₀ (by positivity) _ _
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase hC) (Real.exp_nonneg 1)
    exact (hh.trans_eq (by ring)).trans hm
  rw [Real.norm_of_nonneg (by positivity), he, show d + m + 1 = d + 1 + m by omega, pow_add]
  calc
    _ = C ^ (d + 1) * (1 + (d : ℝ) + m) ^ r *
        (C * ((1 + (m : ℝ)) ^ (3 / 4 : ℝ) / (m : ℝ))) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
      rw [mul_pow, div_pow]
      field_simp
    _ ≤ C ^ (d + 1) * ((2 + (d : ℝ)) ^ r * (m : ℝ) ^ r) *
        (C * ((1 + (m : ℝ)) ^ (3 / 4 : ℝ) / (m : ℝ))) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpoly (by positivity)) (by positivity)) (by positivity)
    _ ≤ C ^ (d + 1) * ((2 + (d : ℝ)) ^ r * (m : ℝ) ^ r) *
        (C * ((1 + (m : ℝ)) ^ (3 / 4 : ℝ) / (m : ℝ))) ^ m * Real.exp m :=
      mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = D * ((m : ℝ) ^ r * (C * ((1 + (m : ℝ)) ^ (3 / 4 : ℝ) / (m : ℝ)) * Real.exp 1) ^ m) := by
      rw [mul_pow (C * ((1 + (m : ℝ)) ^ (3 / 4 : ℝ) / (m : ℝ))) (Real.exp 1), Real.exp_one_pow]
      dsimp only [D]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom (by positivity))
      (by positivity)

def gsum {A : Type*} [AddCommMonoid A] [TopologicalSpace A] (F : ℕ → Gr A) : Gr A :=
  ⟨fun I => ∑' m, F m I⟩

end Bost.Index
