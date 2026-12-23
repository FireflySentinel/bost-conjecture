module

public import Bost.An.Ops.Transport

@[expose] public section

noncomputable section
open Function
open scoped ContDiff
namespace Bost.An.Gr

def Degree (n : ℕ) (f : Gr ℝ) : Prop := ∀ I : Finset ℤ,
  n < I.card ∨ I.card % 2 ≠ n % 2 → f I = 0

namespace Degree
variable {n m : ℕ} {f g : Gr ℝ}
theorem mono (hf : Degree n f) (h : n ≤ m ∧ n % 2 = m % 2) : Degree m f :=
  fun I hI => hf I (by omega)
theorem gt (hf : Degree n f) (I : Finset ℤ) (h : n < I.card) : f I = 0 := hf I (.inl h)
theorem parity (hf : Degree n f) : bar f = (-1:ℤ)^n • f := by
  ext I
  rw [bar_apply, Gr.smul_apply]
  by_cases h : I.card % 2 = n % 2
  · have hh : Even (I.card + n) := Nat.even_iff.mpr (by omega)
    have he : (-1:ℤ)^I.card = (-1)^n := by
      calc
        _ = (-1:ℤ)^I.card * ((-1)^n * (-1)^n) := by
          rw [← pow_add, Even.neg_one_pow ⟨_,rfl⟩, mul_one]
        _ = _ := by rw [← mul_assoc, ← pow_add, hh.neg_one_pow, one_mul]
    rw [he]
  simp [hf I (.inr h)]
theorem zero (n : ℕ) : Degree n 0 := fun _ _ => rfl
theorem one : Degree 0 1 := by
  intro I hi
  rw [one_apply,ite_eq_right (Finset.card_pos.mp (by omega : 0 < I.card)).ne_empty]
theorem oneForm (c : ℤ → ℝ) : Degree 1 (Gr.oneForm c) :=
  fun _ h => oneForm_of_card_ne _ (by omega)
theorem add (hf : Degree n f) (hg : Degree n g) : Degree n (f+g) := by
  intro I hi; rw [Gr.add_apply,hf I hi,hg I hi,add_zero]
theorem sub (hf : Degree n f) (hg : Degree n g) : Degree n (f-g) := by
  intro I hi; rw [Gr.sub_apply,hf I hi,hg I hi,sub_zero]
theorem neg (hf : Degree n f) : Degree n (-f) := by
  intro I hi; rw [Gr.neg_apply,hf I hi,neg_zero]
theorem smul {R : Type*} [SMulZeroClass R ℝ] (a : R) (hf : Degree n f) : Degree n (a • f) := by
  intro I hi; rw [Gr.smul_apply,hf I hi,smul_zero]
theorem sum {ι : Type*} {s : Finset ι} {F : ι → Gr ℝ} (hf : ∀ i ∈ s, Degree n (F i)) :
    Degree n (∑ i ∈ s, F i) := by
  intro I hi; rw [Gr.sum_apply]; exact Finset.sum_eq_zero fun i h => hf i h I hi
theorem mul (hf : Degree n f) (hg : Degree m g) : Degree (n+m) (f*g) := by
  intro I hi
  rw [Gr.mul_apply]
  refine Finset.sum_eq_zero fun J hJ => ?_
  have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hJ)
  by_cases hj : n < J.card ∨ J.card % 2 ≠ n % 2
  · rw [hf J hj,zero_mul,smul_zero]
  rw [hg _ (by omega), mul_zero,smul_zero]
end Degree

def oldD (l : ℤ) (f : (ℤ → ℝ) → Gr ℝ) (v : ℤ → ℝ) : Gr ℝ :=
  ⟨fun I => ∑ i ∈ I.filter (· < l),
    (-1 : ℤ) ^ (I.filter (· < i)).card • pd i (fun x => f x (I.erase i)) v⟩

theorem degree_oldD {f : (ℤ → ℝ) → Gr ℝ} {n : ℕ} (hf : ∀ v, Degree n (f v))
    (l : ℤ) (v : ℤ → ℝ) : Degree (n+1) (oldD l f v) := by
  intro I hI
  refine Finset.sum_eq_zero fun i hi => ?_
  have he : n < (I.erase i).card ∨ (I.erase i).card % 2 ≠ n % 2 := by
    have hpos := Finset.card_pos.mpr ⟨i,(Finset.mem_filter.mp hi).1⟩
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hi).1]; omega
  simp only [fun x => hf x (I.erase i) he, pd_const, smul_zero]

end Bost.An.Gr

namespace Bost.An.Kernel
open Gr
variable {H : Type*} [Group H] (C : Conn H) (b : ℤ → H)

def cut (t : ℝ) := Real.smoothTransition (3 - t)
def len (v : ℤ → ℝ) (l : ℤ) (n : ℕ) := v (l+n) - v l
def dcut (v : ℤ → ℝ) (l : ℤ) (n : ℕ) :=
  deriv cut (len v l n) • (dv (l+n) - dv l : Gr ℝ)

def K (v : ℤ → ℝ) : ℕ → ℤ → Gr ℝ
  | 0,l => C.omega b l v - 1
  | 1,l => C.y b l (l+1) v * (C.omega b (l+1) v - 1)
  | n+2,l => C.y b l (l+1) v * K v (n+1) (l+1) -
      ∑ i ∈ Finset.range (n+1), K v (min i n) (l+2) * K v (n-i) (l+2+i)
termination_by n _ => n
decreasing_by all_goals omega

def W (v : ℤ → ℝ) : ℕ → ℤ → Gr ℝ
  | 0,_ => 0
  | n+1,l => (-1 : ℤ)^n • K C b v n (l+1)

def R (v : ℤ → ℝ) (n : ℕ) (l : ℤ) :=
  -((-1 : ℤ)^n • (dcut v l n * W C b v n l) +
    ∑ i ∈ Finset.range (n+1), (-1 : ℤ)^(n-i) •
      ((cut (len v l i) * cut (len v (l+i) (n-i)) - cut (len v l n)) •
        (W C b v i l * W C b v (n-i) (l+i))))

def connection (v : ℤ → ℝ) (n : ℕ) (l : ℤ) :=
  oneForm fun i => if i < l then
    C.endpoint b v l i + pd i (C.logZ b l (l+n)) v else 0

def S (v : ℤ → ℝ) (n : ℕ) (l : ℤ) :=
  (-1 : ℤ)^n • (oldD l (fun x => R C b x n l) v + connection C b v n l * R C b v n l) +
    ∑ i ∈ Finset.range (n+1), (-1 : ℤ)^(n-i) •
      (cut (len v l i) • (W C b v i l * R C b v (n-i) (l+i)))

variable {b}
theorem degree_H (hb : Tame b) (v : ℤ → ℝ) (l : ℤ) :
    Degree 2 (C.omega b l v - 1) := by
  apply Degree.sub _ (Degree.one.mono (by decide))
  unfold Conn.omega Conn.form
  rw [d_oneForm (fun i => (C.cd_endpoint hb l i).of_le (by simp))]
  exact fun _ h => twoForm_of_card_ne _ (by omega)

theorem degree_K (hb : Tame b) (v : ℤ → ℝ) (n : ℕ) (l : ℤ) :
    Degree (n+2) (K C b v n l) := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 => rw [K]; exact degree_H C hb v l
    | 1 => rw [K]; exact (Degree.oneForm _).mul (degree_H C hb v _)
    | n+2 =>
      rw [K]
      refine Degree.sub (((Degree.oneForm _).mul (ih (n+1) (by omega) _)).mono (by omega))
        (Degree.sum fun i hi => ?_)
      have := Finset.mem_range.mp hi
      exact ((ih (min i n) (by omega) _).mul (ih (n-i) (by omega) _)).mono (by omega)

theorem degree_W (hb : Tame b) (v : ℤ → ℝ) (n : ℕ) (l : ℤ) :
    Degree (n+1) (W C b v n l) := by
  cases n with
  | zero => rw [W]; exact Degree.zero _
  | succ n => rw [W]; exact Degree.smul _ (degree_K C hb v n _)

theorem degree_dcut (v : ℤ → ℝ) (l : ℤ) (n : ℕ) : Degree 1 (dcut v l n) := by
  have h (j : ℤ) : Degree 1 (dv j) := by
    intro I hi; rw [dv_apply,ite_eq_right (by rintro rfl; simp at hi)]
  exact Degree.smul _ ((h _).sub (h _))

theorem degree_R (hb : Tame b) (v : ℤ → ℝ) (n : ℕ) (l : ℤ) :
    Degree (n+2) (R C b v n l) := by
  refine Degree.neg (Degree.add (Degree.smul _ (((degree_dcut _ _ _).mul
    (degree_W C hb v n l)).mono (by omega))) (Degree.sum fun i hi => ?_))
  have := Finset.mem_range.mp hi
  exact Degree.smul _ (Degree.smul _ (((degree_W C hb v i l).mul
    (degree_W C hb v (n-i) _)).mono (by omega)))

theorem degree_S (hb : Tame b) (v : ℤ → ℝ) (n : ℕ) (l : ℤ) :
    Degree (n+3) (S C b v n l) := by
  refine Degree.add (Degree.smul _ (Degree.add (degree_oldD (fun x => degree_R C hb x n l) l v)
    (((Degree.oneForm _).mul (degree_R C hb v n l)).mono (by omega)))) (Degree.sum fun i hi => ?_)
  have := Finset.mem_range.mp hi
  exact Degree.smul _ (Degree.smul _ (((degree_W C hb v i l).mul
    (degree_R C hb v (n-i) _)).mono (by omega)))

end Bost.An.Kernel

namespace Bost.An.Kernel
open Gr Filter Topology
variable {H : Type*} [Group H] (C : Conn H) (b : ℤ → H)

theorem cut_one {t : ℝ} (ht : t ≤ 2) : cut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem cut_zero {t : ℝ} (ht : 3 ≤ t) : cut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem cut_deriv_zero {t : ℝ} (h : t < 2 ∨ 3 < t) : deriv cut t = 0 := by
  rcases h with h | h
  · have he : cut =ᶠ[𝓝 t] (fun _ => 1) := (gt_mem_nhds h).mono fun x hx => cut_one (le_of_lt hx)
    rw [he.deriv_eq, deriv_const]
  · have he : cut =ᶠ[𝓝 t] (fun _ => 0) := (lt_mem_nhds h).mono fun x hx => cut_zero (le_of_lt hx)
    rw [he.deriv_eq, deriv_const]

theorem split_len (v : ℤ → ℝ) (l : ℤ) {n i : ℕ} (hi : i ≤ n) :
    len v l i + len v (l+i) (n-i) = len v l n := by
  unfold len
  rw [show l + (i:ℤ) + ((n-i:ℕ):ℤ) = l + n by omega]
  ring

theorem R_off_of_locally_ordered {v : ℤ → ℝ} {n : ℕ} {l : ℤ}
    (hv : ∀ i j : ℤ, l ≤ i → i ≤ j → j ≤ l+n → v i ≤ v j)
    (h : len v l n < 2 ∨ 6 < len v l n) : R C b v n l = 0 := by
  have hd : dcut v l n = 0 := by
    unfold dcut
    rw [cut_deriv_zero (show len v l n < 2 ∨ 3 < len v l n from h.imp_right (by intro; linarith)),
      zero_smul]
  rw [R, hd, zero_mul,smul_zero,zero_add, neg_eq_zero]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hs := split_len v l hi'
  have hc : cut (len v l i) * cut (len v (l+i) (n-i)) = cut (len v l n) := by
    rcases h with h|h
    · have h₁ : 0 ≤ len v l i := sub_nonneg.mpr (hv _ _ le_rfl (by omega) (by omega))
      have h₂ : 0 ≤ len v (l+i) (n-i) := sub_nonneg.mpr (hv _ _ (by omega) (by omega) (by omega))
      rw [cut_one h.le,cut_one (show len v l i ≤ 2 by linarith),
        cut_one (show len v (l+i) (n-i) ≤ 2 by linarith),one_mul]
    · rw [cut_zero (show 3 ≤ len v l n by linarith)]
      rcases le_or_gt 3 (len v l i) with h'|h'
      · rw [cut_zero h',zero_mul]
      rw [cut_zero (show 3 ≤ len v (l+i) (n-i) by linarith),mul_zero]
  rw [hc,sub_self,zero_smul,smul_zero]

theorem R_off {v : ℤ → ℝ} {n : ℕ} {l : ℤ}
    (hv : ∀ i j : ℤ, l ≤ i → i ≤ j → v i ≤ v j)
    (h : len v l n < 2 ∨ 6 < len v l n) : R C b v n l = 0 :=
  R_off_of_locally_ordered C b (fun i j hi hij _ => hv i j hi hij) h

theorem S_off_of_locally_ordered {v : ℤ → ℝ} {n : ℕ} {l : ℤ}
    (hv : ∀ i j : ℤ, l ≤ i → i ≤ j → j ≤ l+n → v i ≤ v j)
    (h : len v l n < 2 ∨ 9 < len v l n) : S C b v n l = 0 := by
  have hr : len v l n < 2 ∨ 6 < len v l n := h.imp_right (by intro; linarith)
  have hd : oldD l (fun x => R C b x n l) v = 0 := by
    ext I
    refine Finset.sum_eq_zero fun i hi => ?_
    have hil := (Finset.mem_filter.mp hi).2
    have he (x : ℝ) : R C b (update v i x) n l = 0 := by
      apply R_off_of_locally_ordered
      · intro j k hj hk hl
        rw [update_of_ne (show j ≠ i by omega),update_of_ne (show k ≠ i by omega)]
        exact hv j k hj hk hl
      · unfold len
        rw [update_of_ne (show l + (n:ℤ) ≠ i by omega),update_of_ne hil.ne']
        exact hr
    simp only [pd,he,Gr.zero_apply,deriv_const,smul_zero]
  rw [S,hd,R_off_of_locally_ordered C b hv hr,mul_zero,add_zero,smul_zero,zero_add]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hs := split_len v l (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rcases le_or_gt 3 (len v l i) with h'|h'
  · rw [cut_zero h',zero_smul,smul_zero]
  have hm := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h₁ : 0 ≤ len v l i := sub_nonneg.mpr (hv _ _ le_rfl (by omega) (by omega))
  have h₂ : len v (l+i) (n-i) < 2 ∨ 6 < len v (l+i) (n-i) := by
    rcases h with h|h
    · left; linarith
    right; linarith
  rw [R_off_of_locally_ordered C b (fun j k hj hk hl => hv j k (by omega) hk (by omega)) h₂,
    mul_zero,smul_zero,smul_zero]

theorem S_off {v : ℤ → ℝ} {n : ℕ} {l : ℤ} (hv : Monotone v)
    (h : len v l n < 2 ∨ 9 < len v l n) : S C b v n l = 0 :=
  S_off_of_locally_ordered C b (fun _ _ _ hij _ => hv hij) h

end Bost.An.Kernel
