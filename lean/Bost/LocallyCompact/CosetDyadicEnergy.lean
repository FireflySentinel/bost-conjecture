module

public import Bost.LocallyCompact.CosetDyadicScales
public import Bost.An.Conn.Decay

@[expose] public section

noncomputable section
open scoped Classical

namespace Bost.LocallyCompact

open Bost.An.Cn

def dyadicEnergyConstant : ℝ := ∑' j : ℕ, (1+j:ℝ)^5*((√(2:ℝ))⁻¹)^j

theorem summable_dyadicEnergy : Summable fun j : ℕ => (1+j:ℝ)^5*((√(2:ℝ))⁻¹)^j := by
  have h : ‖(√(2:ℝ))⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]; norm_num)
  have he := (summable_pow_mul_geometric_of_norm_lt_one 5 h).comp_injective Nat.succ_injective
  have hz : (√(2:ℝ))⁻¹ ≠ 0 := by positivity
  have h := he.mul_right ((√(2:ℝ))⁻¹)⁻¹
  refine h.congr fun j => ?_
  simp only [Function.comp_def, Nat.cast_succ, pow_succ, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  ring

theorem dyadicEnergy_partial_sum (l : ℕ) :
    (∑ j : Fin l, (1+j:ℝ)^5*((√(2:ℝ))⁻¹)^(j:ℕ)) ≤ dyadicEnergyConstant := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (1+j:ℝ)^5*((√(2:ℝ))⁻¹)^j)]
  exact summable_dyadicEnergy.sum_le_tsum _ (fun i _ => by positivity)

theorem invSquare_partial_sum (l : ℕ) : (∑ j ∈ Finset.range l, (1+(j:ℝ))⁻¹^2) ≤ 2 := by
  have h (k : ℕ) : (∑ j ∈ Finset.range (k+1), (1+(j:ℝ))⁻¹^2) ≤ 2-1/(k+1:ℝ) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      push_cast
      refine (add_le_add ih le_rfl).trans ?_
      have hp : 0 < (k:ℝ)+1 := by positivity
      have hp' : 0 < (k:ℝ)+2 := by positivity
      rw [show 1+((k:ℝ)+1) = (k:ℝ)+2 by ring, show (k:ℝ)+1+1 = (k:ℝ)+2 by ring]
      rw [inv_pow,inv_eq_one_div]
      field_simp
      nlinarith only [show (0:ℝ) ≤ (k:ℝ) by positivity]
  cases l with
  | zero => simp
  | succ k => exact (h k).trans (sub_le_self _ (by positivity))

theorem rescaledKernelEnergy_le {n τ d B K : ℝ} (hn : 0 < n) (hd : 0 < d) (hτ : τ ∈ Set.Icc 0 1)
    (hB : B ≤ K*d) (hK : 0 ≤ K) (j : ℕ) :
    (τ*n/(n*(1+j:ℝ)*√d))^2*B ≤ K*(1+j:ℝ)⁻¹^2 := by
  have hs : (√d)^2 = d := Real.sq_sqrt hd.le
  refine (mul_le_mul_of_nonneg_left hB (sq_nonneg _)).trans ?_
  rw [div_pow,mul_pow,mul_pow,mul_pow,hs,inv_pow]
  have hj : (1+(j:ℝ)) ≠ 0 := by positivity
  have he : τ^2 ≤ 1 := by simpa using (sq_le_sq₀ hτ.1 zero_le_one).mpr hτ.2
  field_simp
  have hp := mul_le_mul_of_nonneg_right he (show 0 ≤ n^2*K*(1+(j:ℝ))^2*d by positivity)
  nlinarith

theorem sqrt_dyadicTimeScale {L n : ℝ} (hL : 0 < L) (_ : 0 < n) (j : ℕ) :
    √(dyadicTimeScale L n j) = (√(2:ℝ))^j*(√L/√n) := by
  induction j with
  | zero => simp [dyadicTimeScale,Real.sqrt_div hL.le]
  | succ j ih =>
    rw [dyadicTimeScale_succ,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),ih,pow_succ]
    ring

theorem sqrt_dyadicTimeScale_ratio {L n : ℝ} (hL : 0 < L) (hn : 0 < n) (j : ℕ) :
    √(dyadicTimeScale L n (j+1))/dyadicTimeScale L n j =
      √(2:ℝ)*(((√(2:ℝ))⁻¹)^j)*(√n/√L) := by
  rw [dyadicTimeScale_succ,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),mul_div_assoc,Real.sqrt_div_self,
    sqrt_dyadicTimeScale hL hn, mul_inv,inv_pow,inv_div]
  ring

theorem dyadicColumnEnergy_sum {L n r A : ℝ} (hL : 0 < L) (hn : 0 < n) (hr : 0 < r) (hA : 0 ≤ A)
    (l : ℕ) (B : Fin l → ℝ) (hB : ∀ j, B j ≤ A*r^2*(1+j:ℝ)^4) (d : ℝ) :
    (∑ j : Fin l, (n*(1+j:ℝ)*√(dyadicTimeScale L n ((j:ℕ)+1)))*
      (4*(Cmu 1)^2*B j / dyadicTimeScale L n j)*(d/r)^2) ≤
      (4*√(2:ℝ)*(Cmu 1)^2*A*(n*√n/√L)*dyadicEnergyConstant)*d^2 := by
  let c := 4*√(2:ℝ)*(Cmu 1)^2*A*(n*√n/√L)*d^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have h (j : Fin l) :
      (n*(1+j:ℝ)*√(dyadicTimeScale L n ((j:ℕ)+1)))*(4*(Cmu 1)^2*B j/dyadicTimeScale L n j)*(d/r)^2 ≤
      c*((1+j:ℝ)^5*((√(2:ℝ))⁻¹)^((j:ℕ))) := by
    calc
      _ ≤ (n*(1+j:ℝ)*√(dyadicTimeScale L n ((j:ℕ)+1)))*
          (4*(Cmu 1)^2*(A*r^2*(1+j:ℝ)^4)/dyadicTimeScale L n j)*(d/r)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB j) (by positivity))
          (dyadicTimeScale_pos hL hn j).le
      _ = n*(1+j:ℝ)*(√(dyadicTimeScale L n ((j:ℕ)+1))/dyadicTimeScale L n j)*
          (4*(Cmu 1)^2*(A*r^2*(1+j:ℝ)^4))*(d/r)^2 := by ring
      _ = _ := by
        rw [sqrt_dyadicTimeScale_ratio hL hn]
        dsimp only [c]
        field_simp
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (dyadicEnergy_partial_sum l) hc).trans_eq (by dsimp only [c]; ring)

end Bost.LocallyCompact
