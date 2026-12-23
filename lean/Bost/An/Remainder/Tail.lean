module

public import Bost.An.Remainder.Words
public import Bost.An.Ops.CausalKernel

@[expose] public section

noncomputable section
open PowerSeries
namespace Bost.An.Ops
open Gr Kernel Node space
variable {H : Type*} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

inductive TailTerm where
  | r | kr | cross

namespace TailTerm
variable (T : TailTerm) (C : Conn H) (p : H → A)
def series : (AddMonoid.End (space.relative C p))⟦X⟧ :=
  match T with
  | r => (space.ops C p).rs
  | kr => (space.ops C p).kr
  | cross => (space.ops C p).cross

def gap (v : ℤ → ℝ) (l : ℤ) (i j : ℕ) :=
  cut (len v l i) * cut (len v (l+i) j) - cut (len v l (i+j))

def form (b : ℤ → H) (v : ℤ → ℝ) (m : ℕ) (l : ℤ) : Gr ℝ :=
  match T with
  | r => R C b v m l
  | kr => ∑ i ∈ Finset.range (m+1), (-1:ℤ)^((m-i)*2) •
      ((cut (len v l i) • K C b v i l) * R C b v (m-i) (l+i))
  | cross =>
      (∑ i ∈ Finset.range (m+1),
        ((-1:ℤ)^((m-i)*2) • (gap v l i (m-i) • (K C b v i l * W C b v (m-i) (l+i))) -
          (-1:ℤ)^((m-i)*1) • (gap v l i (m-i) • (W C b v i l * K C b v (m-i) (l+i))))) -
        (-1:ℤ)^(m+2) • (dcut v l m * K C b v m l)

theorem relative (m : ℕ) :
    RelativeWord m (coeff m (T.series C p)) (fun l y => T.form C y.b y.v m l) := by
  cases T with
  | r =>
    rw [series,Calculus.rs,coeff_mk]
    exact relativeR C p m
  | kr => exact relativeKr C p m
  | cross => exact relativeCross C p m

variable {v v' : ℤ → ℝ} {b b' : ℤ → H} {m : ℕ} {l : ℤ}

theorem gap_zero (hv : Monotone v) (h : len v l m < 2 ∨ 9 < len v l m)
    {i : ℕ} (hi : i ≤ m) : gap v l i (m-i) = 0 := by
  rw [gap,Nat.add_sub_of_le hi]
  have hs := split_len v l hi
  rcases h with h|h
  · have h₁ : 0 ≤ len v l i := sub_nonneg.mpr (hv (by omega))
    have h₂ : 0 ≤ len v (l+i) (m-i) := sub_nonneg.mpr (hv (by omega))
    rw [cut_one h.le,cut_one (show len v l i ≤ 2 by linarith),
      cut_one (show len v (l+i) (m-i) ≤ 2 by linarith),one_mul,sub_self]
  rw [cut_zero (show 3 ≤ len v l m by linarith),sub_zero]
  rcases le_or_gt 3 (len v l i) with h'|h'
  · rw [cut_zero h',zero_mul]
  rw [cut_zero (show 3 ≤ len v (l+i) (m-i) by linarith),mul_zero]

theorem off (b : ℤ → H) (hv : Monotone v)
    (h : len v l m < 2 ∨ 9 < len v l m) : T.form C b v m l = 0 := by
  cases T with
  | r => exact R_off C b (fun _ _ _ e => hv e) (h.imp_right (by intro; linarith))
  | kr =>
    rw [form]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hs := split_len v l (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    rcases le_or_gt 3 (len v l i) with he|he
    · rw [cut_zero he,zero_smul,zero_mul,smul_zero]
    have h₁ : 0 ≤ len v l i := sub_nonneg.mpr (hv (by omega))
    have hh : len v (l+i) (m-i) < 2 ∨ 6 < len v (l+i) (m-i) := by
      rcases h with h|h
      · left; linarith
      right; linarith
    rw [R_off C b (fun _ _ _ e => hv e) hh,mul_zero,smul_zero]
  | cross =>
    have hd : dcut v l m = 0 := by
      rw [dcut,cut_deriv_zero (h.imp_right (show 9 < len v l m → 3 < len v l m from by
        intro; linarith)),zero_smul]
    rw [form,hd,zero_mul,smul_zero,sub_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [gap_zero hv h (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
      zero_smul,zero_smul,smul_zero,smul_zero,sub_self]

theorem same (h : SameCuts C m b b' v v') (hb : Tame b) (hb' : Tame b') :
    T.form C b v m 0 = T.form C b' v' m 0 := by
  cases T with
  | r => exact h.R_eq hb hb' m le_rfl (by omega)
  | kr =>
    rw [form,form]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [h.duration (l:=0) (n:=i) (by omega) (by omega),h.K_eq hb hb' i le_rfl (by omega),
      h.R_eq hb hb' (m-i) (by omega) (by omega)]
  | cross =>
    rw [form,form,dcut,dcut,h.duration (l:=0) (n:=m) (by omega) (by omega),
      h.K_eq hb hb' m le_rfl (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [gap,gap,h.duration (l:=0) (n:=i) (by omega) (by omega),
      h.duration (l:=0+i) (n:=m-i) (by omega) (by omega),h.duration (l:=0) (n:=i+(m-i)) (by omega) (by omega),
      h.K_eq hb hb' i le_rfl (by omega),h.W_eq hb hb' (m-i) (by omega) (by omega),
      h.W_eq hb hb' i le_rfl (by omega),h.K_eq hb hb' (m-i) (by omega) (by omega)]

end TailTerm
end Bost.An.Ops
