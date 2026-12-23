module

public import Bost.An.Ops.Causal

@[expose] public section

noncomputable section
open Function Filter Topology
namespace Bost.An.Ops
open Gr Kernel
variable {H : Type*} [Group H] {C : Conn H}
variable {b b' : ℤ → H} {v v' : ℤ → ℝ} {m : ℤ}
namespace AgreementD
variable (h : AgreementD C m b b' v v') (hb : Tame b) (hb' : Tame b')
include h

theorem duration {l : ℤ} {n : ℕ} (hl : 0 ≤ l) (hm : l+n ≤ m) : len v l n = len v' l n := by
  rw [len,len,h.times _ (by omega) hm,h.times l hl (by omega)]

include hb hb'

theorem K_eq (n : ℕ) {l : ℤ} (hl : 0 ≤ l) (hm : l+n ≤ m) :
    K C b v n l = K C b' v' n l := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 => rw [K,K,h.omega_eq hl (by omega)]
    | 1 => rw [K,K,h.omega_eq (by omega) (by omega),h.y_eq hb hb' hl (by omega) (by omega)]
    | n+2 =>
      rw [K,K,h.y_eq hb hb' hl (by omega) (by omega),ih (n+1) (by omega) (by omega) (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [ih (min i n) (by omega) (by omega) (by omega),ih (n-i) (by omega) (by omega) (by omega)]

theorem W_eq (n : ℕ) {l : ℤ} (hl : 0 ≤ l) (hm : l+n ≤ m) :
    W C b v n l = W C b' v' n l := by
  cases n with
  | zero => rw [W,W]
  | succ n => rw [W,W,h.K_eq hb hb' n (by omega) (by omega)]

theorem R_eq (n : ℕ) {l : ℤ} (hl : 0 ≤ l) (hm : l+n ≤ m) :
    R C b v n l = R C b' v' n l := by
  rw [R,R,h.W_eq hb hb' n hl hm,dcut,dcut,h.duration hl hm]
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [h.duration (l:=l) (n:=i) hl (by omega),
    h.duration (l:=l+i) (n:=n-i) (by omega) (by omega),h.W_eq hb hb' i hl (by omega),
    h.W_eq hb hb' (n-i) (by omega) (by omega)]

end AgreementD
namespace SameCuts
variable (h : SameCuts C m b b' v v') (hb : Tame b) (hb' : Tame b')
include h

theorem connection_eq (n : ℕ) {l : ℤ} (hl : 0 ≤ l) (hm : l+n ≤ m) :
    connection C b v n l = connection C b' v' n l := by
  have he : C.endpoint b v l = C.endpoint b' v' l := by
    funext i
    have hh := congrArg (fun f : Gr ℝ => f {i}) (h.form _ hl (by omega))
    simpa [Conn.form,oneForm_apply] using hh
  unfold connection
  congr 1
  funext i
  rw [he,h.pd_log hl (by omega) hm]

include hb hb'
theorem old_eq (n : ℕ) {l : ℤ} (hl : 0 ≤ l) (hm : l+n ≤ m) :
    oldD l (fun t => R C b t n l) v = oldD l (fun t => R C b' t n l) v' := by
  ext I
  unfold oldD
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (pd_congr i ?_)
  filter_upwards [h.diff i] with t ht
  rw [ht.R_eq hb hb' n hl hm]

theorem S_eq (n : ℕ) {l : ℤ} (hl : 0 ≤ l) (hm : l+n ≤ m) :
    S C b v n l = S C b' v' n l := by
  rw [S,S,h.old_eq hb hb' n hl hm,h.connection_eq n hl hm,h.R_eq hb hb' n hl hm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [h.duration (l:=l) (n:=i) hl (by omega),h.W_eq hb hb' i hl (by omega),
    h.R_eq hb hb' (n-i) (by omega) (by omega)]

end SameCuts
end Bost.An.Ops
