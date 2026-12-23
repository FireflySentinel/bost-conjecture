module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic.NoncommRing

@[expose] public noncomputable section

open Finset Set Filter Topology

namespace Bost.Lafforgue

variable {R : Type*} [NormedRing R] [CompleteSpace R]

def finiteNeumann (x : R) (N : ℕ) : R := ∑ i ∈ range N, x^i

omit [CompleteSpace R] in
theorem finiteNeumann_succ (x : R) (N : ℕ) :
    finiteNeumann x (N+1) = 1+x*finiteNeumann x N := by
  unfold finiteNeumann
  rw [sum_range_succ',pow_zero,mul_sum]
  simp only [pow_succ']
  ac_rfl

theorem finiteNeumann_error (x : R) (h : ‖x‖ < 1) (N : ℕ) :
    (Units.oneSub x h)⁻¹.val-finiteNeumann x N = x^N*(Units.oneSub x h)⁻¹.val := by
  have he := NormedRing.inverse_one_sub_nth_order' N h
  rw [NormedRing.inverse_one_sub x h] at he
  change _ - (∑ i ∈ range N,x^i) = _
  exact (congrArg (fun y => y-(∑ i ∈ range N,x^i)) he).trans (add_sub_cancel_left _ _)

omit [CompleteSpace R] in
theorem finiteNeumann_power_error {u v : R} {K : ℝ} (hK : 1 ≤ K) (hK1 : ‖(1:R)‖ ≤ K)
    (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ K) (n : ℕ) :
    ‖u^n-v^n‖ ≤ n*K^n*‖u-v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hK₀ : 0 ≤ K := zero_le_one.trans hK
    have hpow : ‖v^n‖ ≤ K^(n+1) := by
      rcases n.eq_zero_or_pos with hn|hn
      · simpa only [hn,pow_zero,zero_add,pow_one] using hK1
      · exact ((norm_pow_le' v hn).trans (pow_le_pow_left₀ (norm_nonneg _) hv _)).trans
          (by rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hK₀ n) hK)
    have h' : u^(n+1)-v^(n+1)=u*(u^n-v^n)+(u-v)*v^n := by
      rw [pow_succ',pow_succ']; noncomm_ring
    rw [h']
    calc
      _ ≤ ‖u*(u^n-v^n)‖+‖(u-v)*v^n‖ := norm_add_le _ _
      _ ≤ K*((n:ℝ)*K^n*‖u-v‖)+‖u-v‖*K^(n+1) :=
        add_le_add ((norm_mul_le _ _).trans (mul_le_mul hu ih (norm_nonneg _) hK₀))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)))
      _ = _ := by rw [Nat.cast_succ,pow_succ]; ring

theorem invOneSub_norm_le (x : R) {r : ℝ} (hr : r < 1) (hx : ‖x‖ ≤ r) :
    ‖(Units.oneSub x (hx.trans_lt hr))⁻¹.val‖ ≤ ‖(1:R)‖+(1-r)⁻¹ := by
  change ‖∑' i : ℕ,x^i‖ ≤ _
  have h := tsum_geometric_le_of_norm_lt_one x (hx.trans_lt hr)
  have hinv := inv_anti₀ (sub_pos.mpr hr) (sub_le_sub_left hx (1:ℝ))
  linarith

theorem invPowerNeumann_error (x : R) {r : ℝ} (hr : r < 1) (hx : ‖x‖ ≤ r)
    (n : ℕ) {N : ℕ} (hN : N ≠ 0) :
    let M := ‖(1:R)‖+(1-r)⁻¹
    let K := 2*M+1
    ‖((Units.oneSub x (hx.trans_lt hr))⁻¹.val)^n-(finiteNeumann x N)^n‖ ≤
      n*K^n*M*r^N := by
  let I := (Units.oneSub x (hx.trans_lt hr))⁻¹.val
  let N₀ := finiteNeumann x N
  let M := ‖(1:R)‖+(1-r)⁻¹
  let K := 2*M+1
  have hr0 := (norm_nonneg x).trans hx
  have hM : 0 ≤ M := by dsimp [M]; positivity [sub_pos.mpr hr]
  have hI : ‖I‖ ≤ M := invOneSub_norm_le x hr hx
  have herr : ‖I-N₀‖ ≤ r^N*M := by
    change ‖(Units.oneSub x (hx.trans_lt hr))⁻¹.val-finiteNeumann x N‖ ≤ _
    rw [finiteNeumann_error]
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ hI (norm_nonneg _) (pow_nonneg hr0 _))
    exact (norm_pow_le' x (Nat.pos_of_ne_zero hN)).trans (pow_le_pow_left₀ (norm_nonneg x) hx N)
  have hrN : r^N ≤ 1 := pow_le_one₀ hr0 hr.le
  have hN₀ : ‖N₀‖ ≤ K := by
    have he := (norm_le_norm_add_norm_sub' N₀ I).trans
      (add_le_add hI (by simpa only [norm_sub_rev] using herr))
    exact he.trans (by dsimp [K]; nlinarith [mul_le_of_le_one_left hM hrN])
  have hIK : ‖I‖ ≤ K := hI.trans (by dsimp [K]; linarith)
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hK1 : ‖(1:R)‖ ≤ K :=
    (le_add_of_nonneg_right (inv_nonneg.mpr (sub_pos.mpr hr).le)).trans (by dsimp [K]; linarith)
  refine (finiteNeumann_power_error hK hK1 hIK hN₀ n).trans ?_
  have he := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ (n:ℝ)*K^n)
  exact he.trans_eq (by ring)

end Bost.Lafforgue
