module

public import Bost.Index.GrassJetProduct
public import Bost.An.Scalar.Product

@[expose] public section

noncomputable section
open Set Function
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Scalar Bost.An.Kernel

abbrev ClockForm := (ℤ → ℝ) → Gr ℝ

inductive KernelLetter where
  | y : ℤ → KernelLetter
  | omega : ℤ → KernelLetter

namespace KernelLetter

def first : KernelLetter → ℤ
  | .y i => i
  | .omega i => i

def last : KernelLetter → ℤ
  | .y i => i+1
  | .omega i => i

def degree : KernelLetter → ℕ
  | .y _ => 1
  | .omega _ => 2

def eval {G : Type*} [Group G] (C : Conn G) (b : ℤ → G) : KernelLetter → ClockForm
  | .y i => C.y b i (i+1)
  | .omega i => C.omega b i

theorem smooth {G : Type*} [Group G] (C : Conn G) {b : ℤ → G} (hb : Tame b) (a : KernelLetter) :
    GCD ∞ (a.eval C b) := by
  cases a with
  | y i => exact Kernel.cd_y C hb i (i+1)
  | omega i => exact (C.gcd_form hb i).d (by simp)

end KernelLetter

inductive PolyExpansion (P : ClockForm → Prop) : ℕ → ClockForm → Prop
  | zero : PolyExpansion P 0 0
  | atom {f} (h : P f) : PolyExpansion P 1 f
  | neg {f n} (h : PolyExpansion P n f) : PolyExpansion P n (-f)
  | add {f g n m} (h : PolyExpansion P n f) (k : PolyExpansion P m g) : PolyExpansion P (n+m) (f+g)
  | mono {f n m} (h : PolyExpansion P n f) (hn : n ≤ m) : PolyExpansion P m f

namespace PolyExpansion

variable {P Q R : ClockForm → Prop} {f g : ClockForm} {n m : ℕ}

theorem sub (h : PolyExpansion P n f) (k : PolyExpansion P m g) : PolyExpansion P (n+m) (f-g) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem map (h : PolyExpansion P n f) (hp : ∀ f, P f → Q f) : PolyExpansion Q n f := by
  induction h with
  | zero => exact zero
  | atom h => exact atom (hp _ h)
  | neg _ ih => exact ih.neg
  | add _ _ ih ih' => exact ih.add ih'
  | mono _ h ih => exact ih.mono h

theorem mul_atom (h : P f) (k : PolyExpansion Q m g) (ha : ∀ x y, P x → Q y → R (x*y)) : PolyExpansion R m (f*g) := by
  induction k with
  | zero => rw [mul_zero]; exact zero
  | atom k => exact atom (ha _ _ h k)
  | neg _ ih => rw [mul_neg]; exact ih.neg
  | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'
  | mono _ hm ih => exact ih.mono hm

theorem mul (h : PolyExpansion P n f) (k : PolyExpansion Q m g) (ha : ∀ x y, P x → Q y → R (x*y)) : PolyExpansion R (n*m) (f*g) := by
  induction h with
  | zero => rw [zero_mul,zero_mul]; exact zero
  | atom h => rw [one_mul]; exact mul_atom h k ha
  | neg _ ih => rw [neg_mul]; exact ih.neg
  | add _ _ ih ih' => rw [add_mul,add_mul]; exact ih.add ih'
  | mono _ hn ih => exact ih.mono (Nat.mul_le_mul_right _ hn)

theorem sum {α : Type*} {I : Finset α} {f : α → ClockForm} {k : α → ℕ}
    (h : ∀ i ∈ I, PolyExpansion P (k i) (f i)) : PolyExpansion P (∑ i ∈ I, k i) (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

end PolyExpansion

variable {G : Type*} [Group G]

def KernelMonomial (C : Conn G) (b : ℤ → G) (l r : ℤ) (k : ℕ) (f : ClockForm) : Prop :=
  ∃ s : List KernelLetter, s.length ≤ k ∧ (∀ a ∈ s, l ≤ a.first ∧ a.last ≤ r) ∧ f = (s.map (KernelLetter.eval C b)).prod

namespace KernelMonomial

variable {C : Conn G} {b : ℤ → G} {l r l' r' : ℤ} {k j : ℕ} {f g : ClockForm}

theorem one : KernelMonomial C b l r k 1 := ⟨[],by simp,by simp,by simp⟩

theorem letter (a : KernelLetter) (hl : l ≤ a.first) (hr : a.last ≤ r) (hk : 1 ≤ k) : KernelMonomial C b l r k (a.eval C b) :=
  ⟨[a],by simpa using hk,by simpa using And.intro hl hr,by simp⟩

theorem mono (h : KernelMonomial C b l r k f) (hl : l' ≤ l) (hr : r ≤ r') (hk : k ≤ j) : KernelMonomial C b l' r' j f := by
  obtain ⟨s,hs,ha,rfl⟩ := h
  exact ⟨s,hs.trans hk,fun a ha' => ⟨hl.trans (ha a ha').1,(ha a ha').2.trans hr⟩,rfl⟩

theorem mul (h : KernelMonomial C b l r k f) (hg : KernelMonomial C b l r j g) : KernelMonomial C b l r (k+j) (f*g) := by
  obtain ⟨s,hs,ha,rfl⟩ := h
  obtain ⟨t,ht,hb,rfl⟩ := hg
  refine ⟨s++t,by simpa using Nat.add_le_add hs ht,fun a hc => (List.mem_append.mp hc).elim (ha a) (hb a),?_⟩
  simp [List.map_append,List.prod_append]

end KernelMonomial

theorem kernelK_expansion (C : Conn G) (b : ℤ → G) (n : ℕ) (l : ℤ) :
    PolyExpansion (KernelMonomial C b l (l+n) (n+1)) (Univ.count n) (fun v => K C b v n l) := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 =>
      simp only [K.eq_1,Univ.count,Nat.cast_zero,add_zero,Nat.zero_add]
      change PolyExpansion (KernelMonomial C b l l 1) 2 ((KernelLetter.omega l).eval C b-1)
      exact (PolyExpansion.atom (P := KernelMonomial C b l l 1) (KernelMonomial.letter (.omega l) le_rfl le_rfl le_rfl)).sub (PolyExpansion.atom (KernelMonomial.one (C := C) (b := b) (l := l) (r := l) (k := 1)))
    | 1 =>
      simp only [K.eq_2,Univ.count]
      have h₁ : PolyExpansion (KernelMonomial C b l (l+1) 1) 1 ((KernelLetter.y l).eval C b) :=
        PolyExpansion.atom (KernelMonomial.letter _ le_rfl le_rfl le_rfl)
      have h₂ : PolyExpansion (KernelMonomial C b l (l+1) 1) (Univ.count 0) (fun v => K C b v 0 (l+1)) :=
        (ih 0 (by omega) (l+1)).map fun _ h => h.mono (by omega) (by simp) le_rfl
      simpa only [one_mul,Univ.count,Pi.mul_def,KernelLetter.eval,K.eq_1,Nat.cast_one] using
        (h₁.mul h₂ (R := KernelMonomial C b l (l+1) 2) (fun _ _ h h' => h.mul h'))
    | n+2 =>
      simp only [K.eq_3,Univ.count]
      let P := KernelMonomial C b l (l+(n+2:ℕ)) (n+2+1)
      have h₁ : PolyExpansion P (Univ.count (n+1)) (fun w => C.y b l (l+1) w * K C b w (n+1) (l+1)) := by
        have hy : PolyExpansion (KernelMonomial C b l (l+(n+2:ℕ)) 1) 1 ((KernelLetter.y l).eval C b) :=
          PolyExpansion.atom (KernelMonomial.letter _ le_rfl (by dsimp [KernelLetter.last]; omega) le_rfl)
        have hK := (ih (n+1) (by omega) (l+1)).map fun _ h =>
          h.mono (by omega : l ≤ l+1) (by push_cast; omega : (l+1)+(n+1:ℕ) ≤ l+(n+2:ℕ)) le_rfl
        simpa only [one_mul,Pi.mul_def,KernelLetter.eval] using (hy.mul hK (R := P) (fun _ _ h h' => (h.mul h').mono le_rfl le_rfl (by omega)))
      have h₂ : PolyExpansion P (∑ j ∈ Finset.range (n+1), Univ.count (min j n) * Univ.count (n-j))
          (fun w => ∑ j ∈ Finset.range (n+1), K C b w (min j n) (l+2) * K C b w (n-j) (l+2+j)) := by
        rw [← show (∑ j ∈ Finset.range (n+1), fun w => K C b w (min j n) (l+2) * K C b w (n-j) (l+2+j)) = _ from
          funext fun w => Finset.sum_apply w _ _]
        refine PolyExpansion.sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        have ha := (ih (min j n) (by omega) (l+2)).map fun _ h => h.mono
          (by omega : l ≤ l+2) (by push_cast; omega : l+2+(min j n :ℕ) ≤ l+(n+2:ℕ)) le_rfl
        have hb := (ih (n-j) (by omega) (l+2+j)).map fun _ h => h.mono
          (by omega : l ≤ l+2+j) (by push_cast; omega : l+2+j+(n-j:ℕ) ≤ l+(n+2:ℕ)) le_rfl
        exact ha.mul hb (fun _ _ h h' => (h.mul h').mono le_rfl le_rfl (by omega))
      change PolyExpansion P _ _
      simpa only [Pi.sub_def] using h₁.sub h₂

namespace PolyExpansion

theorem jet_bound {P : ClockForm → Prop} {n : ℕ} {f : ClockForm} (h : PolyExpansion P n f)
    (L : List ℤ) (v : ℤ → ℝ) (I : Finset ℤ) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ x, P x → GCD ∞ x ∧ |grassJet L x v I| ≤ D) : GCD ∞ f ∧ |grassJet L f v I| ≤ n*D := by
  induction h with
  | zero => exact ⟨GCD.const _,by rw [grassJet_zero]; simp⟩
  | atom h => simpa using hb _ h
  | neg _ ih =>
    refine ⟨ih.1.neg,?_⟩
    rw [grassJet_neg,Pi.neg_apply,Gr.neg_apply,abs_neg]
    exact ih.2
  | add _ _ ih ih' =>
    refine ⟨ih.1.add ih'.1,?_⟩
    rw [grassJet_add L ih.1 ih'.1,Pi.add_apply,Gr.add_apply,Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add ih.2 ih'.2)
  | mono _ hm ih => exact ⟨ih.1,ih.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hD)⟩

end PolyExpansion

def letterBound (q : ℕ) (M : ℝ) : ℝ := max 1 (max (4*((2:ℝ)^(q+1)*M)) ((2:ℝ)^(q+1)*(9*((2:ℝ)^(q+1)*M))))

theorem letterBound_one (q : ℕ) (M : ℝ) : 1 ≤ letterBound q M := le_max_left _ _

theorem KernelLetter.jet_control {C : Conn G} {q : ℕ} {M : ℝ} (hC : ConnJointBound C (q+1) M) (hM : 0 ≤ M)
    {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v) (l r : ℤ) (ht : |v r-v l| ≤ 9)
    (a : KernelLetter) (ha : l ≤ a.first ∧ a.last ≤ r) (L : List ℤ) (hL : L.length ≤ q) :
    SmallForm (letterBound q M) (grassJet L (a.eval C b) v) := by
  cases a with
  | y i =>
    apply SmallForm.of_one
    · intro I
      have ht' : |v (i+1)-v i| ≤ 9 := by
        simp only [KernelLetter.first,KernelLetter.last] at ha
        rw [abs_of_nonneg (sub_nonneg.mpr (hv (by omega)))]
        exact (sub_le_sub (hv ha.2) (hv ha.1)).trans ((le_abs_self _).trans ht)
      exact (ConnJointBound.y hC hM b v i (i+1) I L hb hv ht' (hL.trans (Nat.le_succ _))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · intro I hi
      exact grassJet_zeroCoeff _ _ _ _ (fun w => oneForm_of_card_ne _ hi)
  | omega i =>
    apply SmallForm.of_two (zero_le_one.trans (letterBound_one _ _))
    · intro I
      exact (ConnJointBound.omega hC hM b v i I L hb hv hL).trans ((le_max_left _ _).trans (le_max_right _ _))
    · intro I hi
      apply grassJet_zeroCoeff
      intro w
      change C.omega b i w I = 0
      unfold Conn.omega Conn.form
      rw [d_oneForm (fun j => (C.cd_endpoint hb i j).of_le (by simp)),twoForm_of_card_ne _ hi]

theorem KernelMonomial.jet_bound {C : Conn G} {q : ℕ} {M : ℝ} (hC : ConnJointBound C (q+1) M) (hM : 0 ≤ M)
    {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v) {l r : ℤ} (ht : |v r-v l| ≤ 9)
    {k : ℕ} {f : ClockForm} (h : KernelMonomial C b l r k f) (L : List ℤ) (hL : L.length ≤ q) (I : Finset ℤ) :
    GCD ∞ f ∧ |grassJet L f v I| ≤ (k:ℝ)^L.length*(2*degreeBase (letterBound q M) I.card)^I.card := by
  obtain ⟨s,hs,ha,rfl⟩ := h
  have h' : ∀ f ∈ s.map (KernelLetter.eval C b), GCD ∞ f ∧
      ∀ K : List ℤ, K.length ≤ L.length → SmallForm (letterBound q M) (grassJet K f v) := by
    intro f hf
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hf
    exact ⟨a.smooth C hb,fun K hK => KernelLetter.jet_control hC hM hb v hv l r ht a (ha a ha') K (hK.trans hL)⟩
  refine ⟨listProduct_cd _ (fun f hf => (h' f hf).1),?_⟩
  refine (grassJet_product_bound L _ v I (letterBound_one q M) h').trans ?_
  rw [List.length_map]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hs) _) (by unfold degreeBase; have := letterBound_one q M; positivity)

theorem kernelK_clockJet_bound {C : Conn G} {q : ℕ} {M : ℝ} (hC : ConnJointBound C (q+1) M) (hM : 0 ≤ M)
    {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v) (l : ℤ) (n : ℕ)
    (ht : len v l n ≤ 9) (L : List ℤ) (hL : L.length ≤ q) (I : Finset ℤ) :
    |clockJet L (fun w => K C b w n l I) v| ≤ (2*8^n)*(n+1:ℝ)^L.length*(2*degreeBase (letterBound q M) I.card)^I.card := by
  have ht' : |v (l+n)-v l| ≤ 9 := by rw [abs_of_nonneg (sub_nonneg.mpr (hv (by omega)))]; exact ht
  have h := kernelK_expansion C b n l
  let D := (n+1:ℝ)^L.length*(2*degreeBase (letterBound q M) I.card)^I.card
  have hD : 0 ≤ D := by unfold D degreeBase; have := letterBound_one q M; positivity
  have hb' := (h.jet_bound L v I hD (fun f hf => by
    simpa only [D,Nat.cast_add,Nat.cast_one] using KernelMonomial.jet_bound hC hM hb v hv ht' hf L hL I)).2
  have hcount : (Univ.count n : ℝ) ≤ 2*(8:ℝ)^n := by exact_mod_cast Univ.count_le n
  refine hb'.trans ((mul_le_mul_of_nonneg_right hcount hD).trans_eq ?_)
  unfold D
  ring

theorem clockJet_sign (L : List ℤ) (n : ℕ) {f : (ℤ → ℝ) → ℝ} (hf : CD ∞ f) (v : ℤ → ℝ) :
    |clockJet L (fun w => (-1:ℤ)^n • f w) v| = |clockJet L f v| := by
  have he : (fun w => (-1:ℤ)^n • f w) = fun w => (-1:ℝ)^n*f w := by
    funext w
    rw [← Int.cast_smul_eq_zsmul ℝ,smul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [he,clockJet_mul_const L _ hf,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

theorem kernelW_clockJet_bound {C : Conn G} {q : ℕ} {M : ℝ} (hC : ConnJointBound C (q+1) M) (hM : 0 ≤ M)
    {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v) (l : ℤ) (n : ℕ)
    (ht : len v l n ≤ 9) (L : List ℤ) (hL : L.length ≤ q) (I : Finset ℤ) :
    |clockJet L (fun w => W C b w n l I) v| ≤ (2*8^n)*(n+1:ℝ)^L.length*(2*degreeBase (letterBound q M) I.card)^I.card := by
  cases n with
  | zero =>
    simp only [W,Gr.zero_apply]
    have := letterBound_one q M
    exact (clockJet_const_bound L 0 v).trans (by rw [abs_zero]; unfold degreeBase; positivity)
  | succ n =>
    have ht' : len v (l+1) n ≤ 9 := by
      unfold len at ht ⊢
      rw [show l+1+(n:ℤ) = l+(n+1:ℕ) by push_cast; ring]
      linarith [hv (show l ≤ l+1 by omega)]
    simp only [W,Gr.smul_apply]
    rw [clockJet_sign L n (cd_K C hb n (l+1) I)]
    refine (kernelK_clockJet_bound hC hM hb v hv (l+1) n ht' L hL I).trans ?_
    have := letterBound_one q M
    have h₁ : (8:ℝ)^n ≤ 8^(n+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    have h₂ : ((n+1:ℕ):ℝ) ≤ (n:ℝ)+1+1 := by push_cast; linarith
    push_cast
    gcongr <;> first | (unfold degreeBase; positivity) | linarith

end Bost.Index
