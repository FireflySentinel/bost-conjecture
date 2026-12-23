module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section
open scoped CStarAlgebra

namespace Bost.Analytic

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

private theorem positive_pow {b : D} (hb : 0 ≤ b) (n : ℕ) : 0 ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact ((Commute.refl b).pow_left n).mul_nonneg ih hb

theorem succ_mul_norm_mul_complement_pow_le (a : D) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (n : ℕ) :
    (n+1 : ℝ) * ‖a*(1-a)^n‖ ≤ 1 := by
  nontriviality D
  let b := 1-a
  have hb : 0 ≤ b := sub_nonneg.mpr ha₁
  have hComm : Commute a b := (Commute.one_right a).sub_right (Commute.refl a)
  have hPos (k : ℕ) : 0 ≤ a*b^k := (hComm.pow_right k).mul_nonneg ha (positive_pow hb k)
  have hMono : Antitone (fun k : ℕ => a*b^k) := by
    apply antitone_nat_of_succ_le
    intro k
    apply sub_nonneg.mp
    change 0 ≤ a*b^k-a*b^(k+1)
    have hEq : a*b^k-a*b^(k+1) = a*b^k*star a := by
      rw [pow_succ,(IsSelfAdjoint.of_nonneg ha).star_eq]
      unfold b
      noncomm_ring
    rw [hEq]
    exact star_right_conjugate_nonneg (positive_pow hb k) a
  have hSum (k : ℕ) : (∑ i ∈ Finset.range k, a*b^i) = 1-b^k := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [Finset.sum_range_succ,hk,pow_succ]
      rw [(hComm.pow_right k).eq]
      unfold b
      noncomm_ring
  have hBound : (n+1) • (a*b^n) ≤ 1 := calc
    _ = ∑ _i ∈ Finset.range (n+1), a*b^n := by simp
    _ ≤ ∑ i ∈ Finset.range (n+1), a*b^i := Finset.sum_le_sum fun i hi =>
      hMono (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = 1-b^(n+1) := hSum (n+1)
    _ ≤ 1 := sub_le_self _ (positive_pow hb _)
  have hNorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hBound (nsmul_nonneg (hPos n) (n+1))
  rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast] at hNorm
  simpa only [b,Nat.cast_succ,norm_one] using hNorm

end Bost.Analytic
