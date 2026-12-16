import Bost.An.Remainder.Tail
import Bost.An.Remainder.Bound

/-! # An exponential majorant for the long-time coefficients at a fixed scale -/
noncomputable section
namespace Bost.An.Rows.Scale
open Gr Kernel
variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
  {v : ℤ → ℝ} {b : ℤ → H} {d : Scale L a M N ε}

open Ops
open scoped unitInterval
variable {τ : I} {l : ℤ} {m : ℕ} (d)

def prodCost (m : ℕ) := 2^(m+4) * d.baseCost^(m+2)
def tailCost := 128 * d.baseCost^2

theorem tailCost_one : 1 ≤ d.tailCost :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ d.baseCost_one)

theorem prodCost_nn (m : ℕ) : 0 ≤ d.prodCost m := by
  have := zero_le_one.trans d.baseCost_one
  unfold prodCost; positivity

theorem prodCost_bound (m : ℕ) :
    ((m:ℝ)+1)*(2*d.prodCost m+2*d.prodCost m) + d.prodCost m ≤ d.tailCost^(m+1) := by
  have hn := d.prodCost_nn m
  calc
    _ ≤ (2:ℝ)^m*(2*d.prodCost m+2*d.prodCost m) + 2^m*d.prodCost m :=
      add_le_add (mul_le_mul_of_nonneg_right (Scalar.Frame.card_exp m) (by positivity))
        (le_mul_of_one_le_left hn (one_le_pow₀ (by norm_num)))
    _ = (4:ℝ)^m * 80 * d.baseCost^(m+2) := by
      unfold prodCost
      rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,pow_add (2:ℝ) m 4]; ring
    _ ≤ (128:ℝ)^m * 128 * d.baseCost^(2*(m+1)) := by
      have := d.baseCost_one
      gcongr <;> norm_num; omega
    _ = d.tailCost^(m+1) := by rw [tailCost,mul_pow,← pow_mul,pow_succ (128:ℝ)]

theorem basic_bound (τ : I) (hb : Tame b) (hv : Monotone v) (ht : len v l m ≤ 9) :
    d.RowBound v b (m+2) (d.baseCost^(m+1)) (K (d.conn τ) b v m l) ∧
    d.RowBound v b (m+1) (d.baseCost^(m+1)) (W (d.conn τ) b v m l) ∧
    d.RowBound v b (m+2) (d.baseCost^(m+1)) (R (d.conn τ) b v m l) := by
  have h (T : Finset ℤ) := (d.estimates τ).le v b hb hv l m ht T
  have he (T : Finset ℤ) := mul_le_mul_of_nonneg_right (d.bound_base (m:=m))
    (Z_pos L b (v:=v) («I»:=T) (zero_lt_one.trans_le d.hn) d.hr d.hz).le
  have hn := pow_nonneg (zero_le_one.trans d.baseCost_one) (m+1)
  exact ⟨⟨AtMost.of_deg (degree_K _ hb _ _ _),hn,fun T => (h T).1.trans (he T)⟩,
    ⟨AtMost.of_deg (degree_W _ hb _ _ _),hn,fun T => (h T).2.1.trans (he T)⟩,
    ⟨AtMost.of_deg (degree_R _ hb _ _ _),hn,fun T => (h T).2.2.1.trans (he T)⟩⟩

theorem tail_bound (T : TailTerm) (τ : I) (hb : Tame b) (hv : Monotone v)
    (ht : len v l m ≤ 9) :
    d.RowBound v b (m+4) (d.tailCost^(m+1)) (T.form (d.conn τ) b v m l) := by
  have hb0 := zero_le_one.trans d.baseCost_one
  have hp := d.prodCost_nn m
  have hlo (i : ℕ) (hi : i ≤ m) : len v l i ≤ 9 := by
    have hs := split_len v l hi
    have he : 0 ≤ len v (l+i) (m-i) := sub_nonneg.mpr (hv (by omega))
    linarith
  have hhi (i : ℕ) (hi : i ≤ m) : len v (l+i) (m-i) ≤ 9 := by
    have hs := split_len v l hi
    have he : 0 ≤ len v l i := sub_nonneg.mpr (hv (by omega))
    linarith
  have he (i : ℕ) (hi : i ≤ m) :
      2^(m+4) * (d.baseCost^(i+1) * d.baseCost^(m-i+1)) = d.prodCost m := by
    rw [prodCost,← pow_add,show i+1+(m-i+1) = m+2 by omega]
  have hcost := d.prodCost_bound m
  cases T with
  | r =>
    refine (d.basic_bound τ hb hv ht).2.2.mono (by omega)
      (pow_le_pow_left₀ hb0 ?_ _)
    exact (le_self_pow₀ d.baseCost_one (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 128))
  | kr =>
    rw [TailTerm.form]
    refine RowBound.mono (k:=m+4) (B:=((m:ℝ)+1)*d.prodCost m) (RowBound.sum ?_) le_rfl
      (le_trans ?_ hcost)
    · intro i hi
      have hu := ((d.basic_bound τ hb hv (hlo i hi)).1.smul (Scalar.Frame.abs_cut (len v l i)))
      rw [one_mul] at hu
      have hg := (hu.mul (d.basic_bound τ hb hv (hhi i hi)).2.2
        (show i+2+(m-i+2) ≤ m+4 by omega)).sign ((m-i)*2)
      rw [he i hi] at hg
      exact hg
    exact (mul_le_mul_of_nonneg_left (by linarith : d.prodCost m ≤ 2*d.prodCost m+2*d.prodCost m)
      (by positivity : 0 ≤ (m:ℝ)+1)).trans (le_add_of_nonneg_right hp)
  | cross =>
    rw [TailTerm.form]
    have hg := ((d.bound_dcut v b l m).mul (d.basic_bound τ hb hv ht).1
      (show 1+(m+2) ≤ m+4 by omega)).sign (m+2)
    rw [← pow_succ',show m+1+1 = m+2 by omega] at hg
    refine RowBound.mono (RowBound.sub
        (RowBound.sum (B:=2*d.prodCost m + 2*d.prodCost m) ?_) hg) le_rfl hcost
    intro i hi
    obtain ⟨hk,hw,_⟩ := d.basic_bound τ hb hv (hlo i hi)
    obtain ⟨hk',hw',_⟩ := d.basic_bound τ hb hv (hhi i hi)
    have hgap : |TailTerm.gap v l i (m-i)| ≤ 2 := Scalar.Frame.abs_cut₂ _ _ _
    have h1 := hk.mul hw' (show i+2+(m-i+1) ≤ m+4 by omega)
    have h2 := hw.mul hk' (show i+1+(m-i+2) ≤ m+4 by omega)
    rw [he i hi] at h1 h2
    exact ((h1.smul hgap).sign ((m-i)*2)).sub ((h2.smul hgap).sign ((m-i)*1))

end Bost.An.Rows.Scale
