module

public import Bost.An.Ops.Linear
public import Bost.An.Ops.Kernels

@[expose] public section

noncomputable section
namespace Bost.An.Ops
open Gr
variable {H : Type*} [Group H] (C : Conn H)

theorem Within.sum {ι : Type*} {f : ι → Gr ℝ} {s : Finset ι} {l : ℤ}
    (h : ∀ i ∈ s, Within l (f i)) : Within l (∑ i ∈ s, f i) := by
  intro I hn j hj
  by_contra he
  apply hn
  rw [Gr.sum_apply]
  exact Finset.sum_eq_zero fun i hi => by_contra fun h' => he (h i hi _ h' _ hj)

namespace PastForm
omit [Group H]
variable {F G : (ℤ → H) → (ℤ → ℝ) → Gr ℝ} {l r : ℤ}

theorem mono (hf : PastForm F l) (h : l ≤ r) : PastForm F r :=
  fun x hx => hf x (h.trans hx)

theorem mul (hf : PastForm F l) (hg : PastForm G l) : PastForm (fun b v => F b v * G b v) l :=
  fun x hx => ⟨(hf x hx).1.mul (hg x hx).1,
    fun y h => congrArg₂ (· * ·) ((hf x hx).2 y h) ((hg x hx).2 y h)⟩

theorem sub (hf : PastForm F l) (hg : PastForm G l) : PastForm (fun b v => F b v - G b v) l :=
  fun x hx => ⟨(hf x hx).1.sub (hg x hx).1,
    fun y h => congrArg₂ (· - ·) ((hf x hx).2 y h) ((hg x hx).2 y h)⟩

theorem sum {ι : Type*} {s : Finset ι} {F : ι → (ℤ → H) → (ℤ → ℝ) → Gr ℝ}
    (h : ∀ i ∈ s, PastForm (F i) l) : PastForm (fun b v => ∑ i ∈ s, F i b v) l :=
  fun x hx => ⟨Within.sum fun i hi => (h i hi x hx).1,
    fun y hy => Finset.sum_congr rfl fun i hi => (h i hi x hx).2 y hy⟩

end PastForm

theorem past_K (n : ℕ) {l : ℤ} (hl : 0 ≤ l) :
    PastForm (fun b v => Kernel.K C b v n l) (l+n) := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 => simp only [Kernel.K,Nat.cast_zero,add_zero]; exact past_H C hl
    | 1 =>
      simp only [Kernel.K,Nat.cast_one]
      exact (past_y C hl (by omega)).mul (past_H C (by omega))
    | n+2 =>
      simp only [Kernel.K]
      refine PastForm.sub (((past_y C hl (le_add_of_nonneg_right zero_le_one)).mono
        (by omega)).mul ((ih (n+1) (by omega) (l:=l+1) (by omega)).mono (by omega)))
        (PastForm.sum fun i hi => ?_)
      have := Finset.mem_range.mp hi
      exact ((ih (min i n) (by omega) (l:=l+2) (by omega)).mono (by omega)).mul
        ((ih (n-i) (by omega) (l:=l+2+i) (by omega)).mono (by omega))

end Bost.An.Ops
