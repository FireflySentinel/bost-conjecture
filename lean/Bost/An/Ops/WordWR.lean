module

public import Bost.An.Ops.CausalKernel
public import Bost.An.Ops.OldEntry

@[expose] public section

noncomputable section
namespace Bost.An.Ops
open Kernel Gr Node space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable (C : Conn H) (p : H → A)

def wr (b : ℤ → H) (v : ℤ → ℝ) (m : ℕ) (l : ℤ) :=
  ∑ i ∈ Finset.range (m+1), (-1:ℤ)^(m-i) •
    (cut (len v l i) • (W C b v i l * R C b v (m-i) (l+i)))

def wrOp (m : ℕ) :=
  ∑ i ∈ Finset.range (m+1), (space.ops C p).w i * (space.ops C p).r (m-i)

theorem coeff_s (m : ℕ) :
    PowerSeries.coeff m (space.ops C p).ss =
      (space.ops C p).D * (space.ops C p).r m + wrOp C p m := by
  let c := space.ops C p
  rw [Calculus.coeff_ss,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => c.w i * c.r j) m]
  rfl

theorem relativeWR (m : ℕ) : RelativeWord m (wrOp C p m)
    (fun l y => wr C y.b y.v m l) := by
  refine RelativeWord.sum (F:=fun i l y => (-1:ℤ)^(m-i) •
    (cut (len y.v l i) • (W C y.b y.v i l * R C y.b y.v (m-i) (l+i)))) (fun i hi => ?_)
  have he := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have h := (relativeW C p i).mul (relativeR C p (m-i)) (past_W C i).weight 1
    (fun l _ y => (Degree.smul _ (degree_W C y.tame y.v i l)).parity)
  simpa only [he,Nat.mul_one,weight,Wfield,Rfield,smul_mul_assoc] using h

theorem wr_off (b : ℤ → H) {v : ℤ → ℝ} {n : ℕ} {l : ℤ} (hv : Monotone v)
    (h : len v l n < 2 ∨ 9 < len v l n) : wr C b v n l = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  have hs := split_len v l (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rcases le_or_gt 3 (len v l i) with h'|h'
  · rw [cut_zero h',zero_smul,smul_zero]
  have h₁ : 0 ≤ len v l i := sub_nonneg.mpr (hv (by omega))
  have h₂ : len v (l+i) (n-i) < 2 ∨ 6 < len v (l+i) (n-i) := by
    rcases h with h|h
    · left; linarith
    right; linarith
  rw [R_off C b (fun _ _ _ h => hv h) h₂,mul_zero,smul_zero,smul_zero]

theorem AgreementD.wr_eq {C : Conn H} {m : ℕ} {b b' : ℤ → H} {v v' : ℤ → ℝ}
    (h : AgreementD C m b b' v v') (hb : Tame b) (hb' : Tame b') :
    wr C b v m 0 = wr C b' v' m 0 := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [h.duration (l:=0) (n:=i) (by omega) (by omega),h.W_eq hb hb' i le_rfl (by omega),
    h.R_eq hb hb' (m-i) (by omega) (by omega)]

end Bost.An.Ops
