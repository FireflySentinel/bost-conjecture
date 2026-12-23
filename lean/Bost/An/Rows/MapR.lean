module

public import Bost.An.Rows.Admissible
public import Bost.An.Ops.InteriorK
public import Bost.An.Rows.Average

@[expose] public section

noncomputable section
namespace Bost.An.Rows
open Gr Ops Kernel
variable {H : Type} [Group H] {C : Conn H} {b b' : ℤ → H} {v w : ℤ → ℝ} {m : ℤ}
  {p : Gr ℝ →+* Gr ℝ}

structure MapR (C : Conn H) (p : Gr ℝ →+* Gr ℝ) (b b' : ℤ → H)
    (v w : ℤ → ℝ) (m : ℤ) : Prop where
  scal : ∀ (r : ℝ) f, p (r • f) = r • p f
  times : ∀ i, 0 ≤ i → i ≤ m → v i = w i
  dv : ∀ i, 0 ≤ i → i ≤ m → p (Gr.dv i) = Gr.dv i
  omega : ∀ i, 0 ≤ i → i ≤ m → p (C.omega b i v) = C.omega b' i w
  y : ∀ i, 0 ≤ i → i+1 ≤ m → p (C.y b i (i+1) v) = C.y b' i (i+1) w

namespace MapR
variable (h : MapR C p b b' v w m)
include h

theorem duration {l : ℤ} {n : ℕ} (hl : 0 ≤ l) (hm : l+n ≤ m) : len v l n = len w l n := by
  rw [len,len,h.times _ (by omega) hm,h.times l hl (by omega)]

theorem k (n : ℕ) {l : ℤ} (hl : 0 ≤ l) (hm : l+n ≤ m) :
    p (K C b v n l) = K C b' w n l := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 => rw [K,K,map_sub,map_one,h.omega l hl (by omega)]
    | 1 => rw [K,K,map_mul,map_sub,map_one,h.omega _ (by omega) (by omega),h.y _ hl (by omega)]
    | n+2 =>
      rw [K,K,map_sub,map_mul,h.y _ hl (by omega),ih (n+1) (by omega) (by omega) (by omega),
        map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [map_mul,ih (min i n) (by omega) (by omega) (by omega),ih (n-i) (by omega) (by omega) (by omega)]

theorem wd (n : ℕ) {l : ℤ} (hl : 0 ≤ l) (hm : l+n ≤ m) :
    p (W C b v n l) = W C b' w n l := by
  cases n with
  | zero => rw [W,W,map_zero]
  | succ n => rw [W,W,map_zsmul,h.k n (by omega) (by omega)]

theorem r (n : ℕ) {l : ℤ} (hl : 0 ≤ l) (hm : l+n ≤ m) :
    p (R C b v n l) = R C b' w n l := by
  rw [R,R,map_neg,map_add,map_zsmul,map_mul,h.wd n hl hm,dcut,dcut,h.scal,map_sub,
    h.dv _ (by omega) hm,h.dv _ hl (by omega),h.duration hl hm,map_sum]
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [map_zsmul,h.scal,map_mul,h.duration (n:=i) hl (by omega),
    h.duration (l:=l+i) (n:=n-i) (by omega) (by omega),h.wd i hl (by omega),
    h.wd (n-i) (by omega) (by omega)]

theorem term {J : Finset ℤ} (hj : ∀ i ∈ J, 0 ≤ i ∧ i ≤ m) (hm : 0 ≤ m) :
    p (terminal m J) = terminal m J := by
  unfold terminal
  rw [map_list_prod,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  obtain ⟨hl,hr⟩ := hj i (by simpa using hi)
  simp [h.dv i hl hr,h.dv m hm le_rfl]

end MapR
end Bost.An.Rows
