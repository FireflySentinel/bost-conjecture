import Bost.An.Scalar.Differential

/-!
# Exponential bounds on the terms in the universal recursion
-/

noncomputable section
namespace Bost.An.Scalar
open Gr Kernel
variable {H : Type} [Group H]

/-- A common bound for the number of terms and the number after differentiating. -/
def terms (m : ℕ) := 2^(m+1) * Univ.count m

theorem terms_zero : terms 0 = 4 := by norm_num [terms,Univ.count]
theorem terms_one : terms 1 = 8 := by norm_num [terms,Univ.count]

theorem terms_succ (m : ℕ) : terms (m+2) =
    2 * (1 * terms (m+1)) +
      ∑ a ∈ Finset.range (m+1), 2 * (terms (min a m) * terms (m-a)) := by
  unfold terms
  rw [Univ.count.eq_3,mul_add,Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun a ha => ?_
    have h := Finset.mem_range.mp ha
    rw [show m+2+1 = 1 + ((min a m + 1) + (m-a+1)) by omega, pow_add,pow_add]
    ring

theorem terms_le (m : ℕ) : (terms m : ℝ) ≤ 16 ^ (m+1) := by
  have h : terms m ≤ 16 ^ (m+1) := by
    unfold terms
    calc
      _ ≤ 2^(m+1) * (2 * 8^m) := Nat.mul_le_mul_left _ (Univ.count_le _)
      _ = 4 * 16^m := by rw [show 16 = 2*8 by rfl, mul_pow,pow_succ]; ring
      _ ≤ _ := by rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ (by decide)
  exact_mod_cast h

namespace Frame
variable (F : Frame H)

/-- Bounds for one differentiation or one connection coefficient. -/
structure Auxiliary : Prop where
  pdM : ∀ k s i j, |Conn.pd (fun w => F.C.M w F.b s i j) k F.v| ≤ F.P / 9
  pdB : ∀ k s i, |Conn.pd (fun w => F.C.beta w F.b s i) k F.v| ≤ F.P / 9
  a : ∀ s i, |F.C.a F.v F.b s i| ≤ F.P / 2
  beta : 9 * F.B ≤ F.P / 2
  cutoff : ∀ t, 2 * |deriv cut t| ≤ F.P

def Within (l : ℤ) (m : ℕ) := F.start ≤ F.v l ∧ F.v (l+m) ≤ F.start + 9

theorem Within.sub {F : Frame H} {l l' : ℤ} {m n : ℕ} (h : F.Within l m)
    (hl : l ≤ l') (hr : l'+(n:ℤ) ≤ l+m) : F.Within l' n :=
  ⟨h.1.trans (F.mono hl),(F.mono hr).trans h.2⟩

theorem Within.le {F : Frame H} {l : ℤ} {m : ℕ} (h : F.Within l m) : len F.v l m ≤ 9 :=
  by unfold len; linarith [h.1,h.2]

variable {F} (hF : F.Auxiliary)
include hF

theorem first_H {i l : ℤ} (hi : i < l) (hl : F.Within l 0) :
    F.First i 0 (terms 0) (fun w => F.C.omega F.b l w - 1) := by
  rw [terms_zero]
  refine ⟨(cd_H F.C F.tame l).of_le (by simp),?_,?_⟩
  · have h1 : F.Core 0 (F.V (F.v l)) := by
      refine ⟨[],[],[F.v l],by simp,?_,by simp [form,wedge,pairs]⟩
      simp [Range,hl.1,show F.v l ≤ F.start + 9 by simpa using hl.2]
    have h2 : F.Core 0 (pair F.U l) :=
      ⟨[],[l],[],by simp,by simp [Range],by simp [form,wedge,pairs]⟩
    rw [omega_eq F.C F.tame]
    exact ((Expansion.atom h1 |>.add (.atom h2)).sub (.atom (Core.one F le_rfl))).mono (by decide)
  · refine (Expansion.atom (Hit.of_bound (Bound.of_le F.Ppos.le ?_) le_rfl)).mono (by decide)
    intro I
    exact (pd_curv_le F.C F.tame F.v hi (div_nonneg F.Ppos.le (by norm_num))
      (hF.pdM i _) (hF.pdB i _) I).trans (by linarith [F.Ppos])

theorem first_y {i l : ℤ} (hi : i < l) (hl : F.Within l 1) :
    F.First i (F.width l) 1 (F.C.y F.b l (l+1)) := by
  refine ⟨(cd_y F.C F.tame _ _).of_le (by simp),Expansion.atom ?_,Expansion.atom ?_⟩
  · exact ⟨[l],[],[],by simp,by simp [Range],by simp [form,wedge,Conn.y,pairs];rfl⟩
  · refine Hit.of_bound (Bound.of_le F.Ppos.le ?_) (F.width_nn _)
    intro I
    exact (pd_y_le F.C F.tame F.v F.mono hi (by simpa [len] using hl.le)
      (div_nonneg F.Ppos.le (by norm_num)) (hF.pdB i) I).trans (by linarith)

theorem first_K (m : ℕ) {i l : ℤ} (hi : i < l) (hl : F.Within l m) :
    F.First i (len F.v l m) (terms m) (fun w => K F.C F.b w m l) := by
  induction m using Nat.strong_induction_on generalizing l with
  | h m ih =>
    match m with
    | 0 =>
      simp only [K.eq_1]
      simpa [len] using first_H hF hi hl
    | 1 =>
      simp only [K.eq_2]
      have ha := (first_y hF hi hl).mul
        (first_H hF (show i < l+1 by omega) (hl.sub (by omega) (by omega)))
      simpa [terms_one,terms_zero,width,len] using ha
    | m+2 =>
      simp only [K.eq_3]
      rw [terms_succ]
      refine First.sub ?_ ?_
      · refine ((first_y hF hi (hl.sub le_rfl (by omega))).mul
          (ih (m+1) (by omega) (show i < l+1 by omega) (hl.sub (by omega) (by omega)))).mono ?_ le_rfl
        unfold width len
        rw [show l+1+((m+1:ℕ):ℤ) = l+((m+2:ℕ):ℤ) by omega]
        linarith
      · refine First.sum (fun j hj => ?_)
        have hj' := Finset.mem_range.mp hj
        refine ((ih (min j m) (by omega) (show i < l+2 by omega) (hl.sub (by omega) (by omega))).mul
          (ih (m-j) (by omega) (show i < l+2+j by omega)
          (hl.sub (by omega) (by omega)))).mono ?_ le_rfl
        unfold len
        rw [min_eq_left (by omega : j ≤ m),
          show l+2+(j:ℤ)+((m-j:ℕ):ℤ) = l+((m+2:ℕ):ℤ) by omega]
        linarith [F.mono (show l ≤ l+2 by omega)]

end Frame
end Bost.An.Scalar
