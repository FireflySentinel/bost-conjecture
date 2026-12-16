import Bost.An.Ops.Kernels

/-! # Matrix entries in terminal relative coordinates -/
noncomputable section
open Function
namespace Bost.An.Kernel
open Gr

def terminal (m : ℤ) (J : Finset ℤ) : Gr ℝ :=
  ((J.sort (· ≤ ·)).map fun j => dv j - dv m).prod

def future (m : ℕ) : Finset ℤ := Finset.Ioc 0 m

def entry (a : Gr ℝ) (m : ℕ) (I J : Finset ℤ) : ℝ :=
  (-1) ^ (m * I.card) * (a * terminal m J) (I ∪ future m)

theorem degree_terminal (m : ℤ) (J : Finset ℤ) : Degree J.card (terminal m J) := by
  have aux (L : List ℤ) : Degree L.length ((L.map fun j => dv j - dv m).prod) := by
    induction L with
    | nil => simpa using Degree.one
    | cons j L ih =>
      have hd (i : ℤ) : Degree 1 (dv i) := by
        intro I hI; rw [dv_apply,ite_eq_right (by rintro rfl; simp at hI)]
      simpa only [List.length_cons,List.map_cons,List.prod_cons,Nat.add_comm 1] using
        ((hd j).sub (hd m)).mul ih
  simpa [terminal] using aux (J.sort (· ≤ ·))

theorem future_card (m : ℕ) : (future m).card = m := by simp [future,Int.card_Ioc]
theorem union_card (m : ℕ) {I : Finset ℤ} (hi : ∀ i ∈ I, i < 0) :
    (I ∪ future m).card = I.card + m := by
  rw [Finset.card_union_of_disjoint, future_card]
  exact Finset.disjoint_left.mpr fun i h k => lt_asymm (hi i h) (Finset.mem_Ioc.mp k).1

theorem entry_degree {a : Gr ℝ} {m d : ℕ} (ha : Degree (m+d) a)
    {I J : Finset ℤ} (hi : ∀ i ∈ I, i < 0) (hne : entry a m I J ≠ 0) :
    I.card ≤ J.card + d ∧ I.card % 2 = (J.card + d) % 2 := by
  by_contra hx
  apply hne
  rw [entry,(ha.mul (degree_terminal m J)) _ (by rw [union_card m hi]; omega),mul_zero]

def AtMost (n : ℕ) (a : Gr ℝ) := ∀ I : Finset ℤ, n < I.card → a I = 0

namespace AtMost
variable {n m : ℕ} {a b : Gr ℝ}
theorem of_deg (ha : Degree n a) : AtMost n a := ha.gt
theorem zero (n : ℕ) : AtMost n 0 := of_deg (Degree.zero _)
theorem mono (ha : AtMost n a) (h : n ≤ m) : AtMost m a := fun I hi => ha I (by omega)
theorem add (ha : AtMost n a) (hb : AtMost n b) : AtMost n (a+b) := by
  intro I hi; rw [Gr.add_apply,ha I hi,hb I hi,add_zero]
theorem sub (ha : AtMost n a) (hb : AtMost n b) : AtMost n (a-b) := by
  intro I hi; rw [Gr.sub_apply,ha I hi,hb I hi,sub_zero]
theorem neg (ha : AtMost n a) : AtMost n (-a) := by
  intro I hi; rw [Gr.neg_apply,ha I hi,neg_zero]
theorem smul {R : Type*} [SMulZeroClass R ℝ] (c : R) (ha : AtMost n a) : AtMost n (c • a) := by
  intro I hi; rw [Gr.smul_apply,ha I hi,smul_zero]
theorem sum {ι : Type*} {s : Finset ι} {F : ι → Gr ℝ} (hf : ∀ i ∈ s, AtMost n (F i)) :
    AtMost n (∑ i ∈ s, F i) := by
  intro I hi; rw [Gr.sum_apply]; exact Finset.sum_eq_zero fun i h => hf i h I hi
theorem mul (ha : AtMost n a) (hb : AtMost m b) : AtMost (n+m) (a*b) := by
  intro I hi
  rw [Gr.mul_apply]
  refine Finset.sum_eq_zero fun J hJ => ?_
  have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hJ)
  by_cases hj : n < J.card
  · rw [ha J hj,zero_mul,smul_zero]
  rw [hb _ (by omega), mul_zero,smul_zero]
theorem entry_zero (ha : AtMost n a) (m : ℕ) {I J : Finset ℤ}
    (hi : ∀ i ∈ I, i < 0) (hd : n + J.card < I.card + m) : entry a m I J = 0 := by
  rw [entry,(ha.mul (of_deg (degree_terminal m J))) _ (by rw [union_card m hi]; omega),mul_zero]
end AtMost

variable {H : Type} [Group H] {C : Conn H} (b : ℤ → H)
def Flat (C : Conn H) := ∀ v b s i, C.a v b s i = 0

namespace Flat
variable (h : Flat C)
include h

theorem omega_zero (v : ℤ → ℝ) (l : ℤ) : C.omega b l v = 0 := by
  unfold Conn.omega Conn.form Conn.endpoint
  simp [Conn.theta,h _,d_const]
theorem y_zero (v : ℤ → ℝ) (l r : ℤ) : C.y b l r v = 0 := by
  simp [Conn.y,Conn.beta,Conn.M,Conn.pd,h _]
theorem z_one (v : ℤ → ℝ) (l r : ℤ) : C.z b l r v = 1 := by
  simp [Conn.z,Conn.logZ,Conn.theta,h _]
theorem K_scalar (v : ℤ → ℝ) (n : ℕ) (l : ℤ) : AtMost 0 (K C b v n l) := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 => rw [K,h.omega_zero,zero_sub]; exact (AtMost.of_deg Degree.one).neg
    | 1 => rw [K,h.y_zero,zero_mul]; exact AtMost.zero _
    | n+2 =>
      rw [K,h.y_zero,zero_mul,zero_sub]
      exact AtMost.neg (AtMost.sum fun i _ =>
        (ih (min i n) (by omega) _).mul (ih (n-i) (by omega) _))

theorem W_scalar (v : ℤ → ℝ) (n : ℕ) (l : ℤ) : AtMost 0 (W C b v n l) := by
  cases n with
  | zero => rw [W]; exact AtMost.zero _
  | succ n => rw [W]; exact AtMost.smul _ (h.K_scalar b v n _)

theorem R_low (v : ℤ → ℝ) (n : ℕ) (l : ℤ) : AtMost 1 (R C b v n l) := by
  refine AtMost.neg (AtMost.add (AtMost.smul _
    ((AtMost.of_deg (degree_dcut _ _ _)).mul (h.W_scalar b v n l))) (AtMost.sum fun i _ => ?_))
  exact AtMost.smul _ (AtMost.smul _ (((h.W_scalar b v i l).mul
    (h.W_scalar b v (n-i) _)).mono (by decide)))

end Flat
end Bost.An.Kernel

namespace Bost.An.Kernel
open Gr
variable {H : Type} [Group H] {C : Conn H} (b : ℤ → H)

theorem R_zero (v : ℤ → ℝ) (l : ℤ) : R C b v 0 l = 0 := by simp [R,W]

theorem cut_integral :
    (∫ t in (0:ℝ)..3, -deriv cut t) = 1 := by
  have hd : ContDiff ℝ 1 cut :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
    (fun t _ => hd.differentiable one_ne_zero t)
    ((hd.continuous_deriv le_rfl).intervalIntegrable _ _),cut_zero le_rfl,cut_one (by norm_num)]
  norm_num

namespace Flat
variable (h : Flat C)
include h

theorem K_const (b' : ℤ → H) (v v' : ℤ → ℝ) (n : ℕ) (l : ℤ) :
    K C b v n l = K C b' v' n l := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 => rw [K,K,h.omega_zero,h.omega_zero]
    | 1 => rw [K,K,h.y_zero,h.y_zero,zero_mul,zero_mul]
    | n+2 =>
      rw [K,K,h.y_zero,h.y_zero,zero_mul,zero_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [ih (min i n) (by omega),ih (n-i) (by omega)]
theorem W_const (b' : ℤ → H) (v v' : ℤ → ℝ) (n : ℕ) (l : ℤ) :
    W C b v n l = W C b' v' n l := by
  cases n with
  | zero => rw [W,W]
  | succ n => rw [W,W,h.K_const b b' v v']

theorem R_const (b' : ℤ → H) (v v' : ℤ → ℝ) (n : ℕ) (l : ℤ)
    (he : ∀ i ≥ l, v i = v' i) : R C b v n l = R C b' v' n l := by
  have hl (i : ℤ) (hi : l ≤ i) (k : ℕ) : len v i k = len v' i k := by
    rw [len,len,he _ hi,he _ (by omega)]
  rw [R,R,dcut,dcut,hl _ le_rfl,h.W_const b b' v v']
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hl _ le_rfl,hl _ (by omega),h.W_const b b' v v',h.W_const b b' v v']

theorem R_entry (v : ℤ → ℝ) {n : ℕ} {I J : Finset ℤ}
    (hi : ∀ i ∈ I, i < 0) (hne : I.Nonempty) (hj : J ⊆ Finset.Ioo 0 (n:ℤ)) :
    entry (R C b v n 0) n I J = 0 := by
  cases n with
  | zero => simp [R_zero,entry]
  | succ n =>
    have hh := Finset.card_le_card hj
    rw [Int.card_Ioo] at hh
    have := Finset.card_pos.mpr hne
    exact (h.R_low b v _ _).entry_zero _ hi (by omega)

theorem RJ (v : ℤ → ℝ) (n : ℕ) :
    entry (R C b v n 0) n ∅ ∅ = if n = 1 then -deriv cut (v 1 - v 0) else 0 := by
  match n with
  | 0 => simp [R_zero,entry]
  | 1 =>
    have hf : future 1 = {1} := by ext i; simp [future]; omega
    simp [entry,R,W,K,h.omega_zero,Finset.sum_range_succ,terminal,hf,dcut,len,dv_apply]
  | n+2 =>
    rw [ite_eq_right (by omega)]
    exact (h.R_low b v _ _).entry_zero _ (by simp) (by simp)

theorem oldD_zero (v : ℤ → ℝ) (n : ℕ) (l : ℤ) :
    oldD l (fun x => R C b x n l) v = 0 := by
  ext I
  refine Finset.sum_eq_zero fun i hi => ?_
  have := (Finset.mem_filter.mp hi).2
  have he (x : ℝ) : R C b (update v i x) n l = R C b v n l :=
    h.R_const b b _ _ _ _ (fun j hj => update_of_ne (by omega) _ _)
  simp only [pd, he, deriv_const,smul_zero]

theorem connection_zero (v : ℤ → ℝ) (n : ℕ) (l : ℤ) :
    connection C b v n l = 0 := by
  simp [connection,Conn.endpoint,Conn.theta,Gr.pd,Conn.logZ,h _]

theorem S_entry {v : ℤ → ℝ} (hv : Monotone v) {n : ℕ} {I J : Finset ℤ}
    (hi : ∀ i ∈ I, i < 0) (hj : J ⊆ Finset.Ioo 0 (n:ℤ))
    (hwin : ∀ j ∈ J, v n - v j ≤ 1) :
    entry (S C b v n 0) n I J = 0 := by
  rw [S,h.oldD_zero,h.connection_zero,zero_mul,add_zero,smul_zero,zero_add,entry,Finset.sum_mul,
    Gr.sum_apply]
  suffices (∑ i ∈ Finset.range (n+1),
      (((-1 : ℤ)^(n-i) • (cut (len v 0 i) • (W C b v i 0 * R C b v (n-i) (0+i)))) *
        terminal n J : Gr ℝ) (I ∪ future n)) = 0 by rw [this,mul_zero]
  refine Finset.sum_eq_zero fun i hi' => ?_
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi')
  by_cases h₀ : i = 0
  · simp [h₀,W]
  by_cases hlen : len v (0+i) (n-i) < 2
  · rw [R_off C b (fun _ _ _ h => hv h) (Or.inl hlen)]; simp
  have hgap : 2 ≤ v n - v i := by
    unfold len at hlen
    rw [show (0:ℤ) + i + ((n-i:ℕ):ℤ) = n by omega,zero_add] at hlen
    exact le_of_not_gt hlen
  have hin : i < n := lt_of_le_of_ne hle (by rintro rfl; linarith)
  have hsub : J ⊆ Finset.Ioo (i:ℤ) (n:ℤ) := by
    intro j hj'
    have h := hwin j hj'
    refine Finset.mem_Ioo.mpr ⟨?_,(Finset.mem_Ioo.mp (hj hj')).2⟩
    by_contra! hji
    linarith [hv hji]
  have hc := Finset.card_le_card hsub
  rw [Int.card_Ioo] at hc
  refine (AtMost.mul (AtMost.smul _ (AtMost.smul _ ((h.W_scalar b v _ _).mul
    (h.R_low b v _ _)))) (AtMost.of_deg (degree_terminal n J))) _ ?_
  rw [union_card n hi]; omega

end Flat
end Bost.An.Kernel
