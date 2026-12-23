module

public import Bost.Index.FormJetBounds

@[expose] public section

noncomputable section
open Set Function
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Kernel

variable {G : Type*} [Group G]

def kernelJetScale (q : ℕ) (M : ℝ) : ℝ := 2*letterBound q M

def kernelJetCost (q m : ℕ) : ℝ := 2*8^m*(m+1:ℝ)^q

theorem kernelJetScale_one (q : ℕ) (M : ℝ) : 1 ≤ kernelJetScale q M := by unfold kernelJetScale; linarith [letterBound_one q M]

theorem kernelW_formJetBound {C : Conn G} {q : ℕ} {M : ℝ} (hC : ConnJointBound C (q+1) M) (hM : 0 ≤ M)
    {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v) (l : ℤ) (m : ℕ) (ht : len v l m ≤ 9) :
    FormJetBounds v q (kernelJetScale q M) (kernelJetCost q m) (fun w => W C b w m l) := by
  refine ⟨cd_W C hb m l,kernelJetScale_one q M,by unfold kernelJetCost; positivity,fun L I hL => ?_⟩
  have h := kernelW_clockJet_bound hC hM hb v hv l m ht L hL I
  refine h.trans ?_
  unfold kernelJetScale kernelJetCost
  have hb' : 0 ≤ degreeBase (letterBound q M) I.card := by unfold degreeBase; have := letterBound_one q M; positivity
  rw [show degreeBase (2*letterBound q M) I.card = 2*degreeBase (letterBound q M) I.card by unfold degreeBase; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg m)) hL) (by positivity)) (by positivity)

theorem dcut_formJetBound (v : ℤ → ℝ) (q : ℕ) {U A : ℝ} (hU : 1 ≤ U) (hA : 1 ≤ A)
    (hcut : ∀ v i n (L : List ℤ), L.length ≤ q → |clockJet L (fun w => cut (len w i n)) v| ≤ U ∧
      |clockJet L (fun w => deriv cut (len w i n)) v| ≤ U) (l : ℤ) (m : ℕ) :
    FormJetBounds v q A (2*U) (fun w => dcut w l m) := by
  refine FormJetBounds.of_bound (cd_dcut l m) hA (by positivity) fun L I hL => ?_
  let c := (dv (l+m) - dv l : Gr ℝ) I
  have hc : |c| ≤ 2 := by
    have hb (j : ℤ) : |(dv j : Gr ℝ) I| ≤ 1 := by rw [dv_apply]; split_ifs <;> norm_num
    exact (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (by norm_num))
  change |clockJet L (fun w => deriv cut (len w l m)*c) v| ≤ _
  simp_rw [mul_comm _ c]
  rw [clockJet_mul_const L c (CD.comp cut_smooth.deriv' (cd_len l m)),abs_mul]
  exact mul_le_mul hc (hcut v l m L hL).2 (abs_nonneg _) zero_le_two

theorem gap_clockJet_bound (v : ℤ → ℝ) (q : ℕ) {U : ℝ} (hU : 1 ≤ U)
    (hcut : ∀ v i n (L : List ℤ), L.length ≤ q → |clockJet L (fun w => cut (len w i n)) v| ≤ U ∧
      |clockJet L (fun w => deriv cut (len w i n)) v| ≤ U) (l : ℤ) (m j : ℕ) (L : List ℤ) (hL : L.length ≤ q) :
    |clockJet L (fun w => cut (len w l j)*cut (len w (l+j) (m-j))-cut (len w l m)) v| ≤ (2:ℝ)^q*U^2+U := by
  have h₁ := clockJet_mul_bound L v (cd_cut l j) (cd_cut (l+j) (m-j)) (zero_le_one.trans hU) (zero_le_one.trans hU)
    (fun K hK => (hcut v l j K (hK.trans hL)).1) (fun K hK => (hcut v (l+j) (m-j) K (hK.trans hL)).1)
  rw [clockJet_sub L ((cd_cut l j).mul (cd_cut (l+j) (m-j))) (cd_cut l m)]
  refine (abs_sub _ _).trans ((add_le_add h₁ (hcut v l m L hL).1).trans ?_)
  rw [pow_two]
  exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hL)
    (mul_nonneg (zero_le_one.trans hU) (zero_le_one.trans hU))) le_rfl

def residualRCost (q : ℕ) (U : ℝ) (m : ℕ) : ℝ :=
  (4*(2:ℝ)^q*U+4*((2:ℝ)^q)^2*((2:ℝ)^q*U^2+U))*8^m*(m+1:ℝ)^(2*q+1)

theorem kernelR_formJetBound {C : Conn G} {q : ℕ} {M : ℝ} (hC : ConnJointBound C (q+1) M) (hM : 0 ≤ M)
    {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v) (l : ℤ) (m : ℕ) (ht : len v l m ≤ 9)
    {U : ℝ} (hU : 1 ≤ U) (hcut : ∀ v i n (L : List ℤ), L.length ≤ q → |clockJet L (fun w => cut (len w i n)) v| ≤ U ∧
      |clockJet L (fun w => deriv cut (len w i n)) v| ≤ U) :
    FormJetBounds v q (2*kernelJetScale q M) (residualRCost q U m) (fun w => Kernel.R C b w m l) := by
  let A := kernelJetScale q M
  have hA : 1 ≤ A := kernelJetScale_one _ _
  let D₁ := 4*(2:ℝ)^q*U*8^m*(m+1:ℝ)^(2*q+1)
  let D₂ := 4*((2:ℝ)^q)^2*((2:ℝ)^q*U^2+U)*8^m*(m+1:ℝ)^(2*q)
  have hD₂ : 0 ≤ D₂ := by unfold D₂; positivity
  have hfirst : FormJetBounds v q (2*A) D₁ (fun w => (-1:ℤ)^m • (dcut w l m * W C b w m l)) := by
    refine ((dcut_formJetBound v q hU hA hcut l m).mul (kernelW_formJetBound hC hM hb v hv l m ht)).sign m |>.mono le_rfl le_rfl ?_
    unfold D₁ kernelJetCost
    have hpow : (m+1:ℝ)^q ≤ (m+1:ℝ)^(2*q+1) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by omega)
    calc _ = (4*(2:ℝ)^q*U*8^m)*(m+1:ℝ)^q := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hterms (j : ℕ) (hj : j ∈ Finset.range (m+1)) : FormJetBounds v q (2*A) D₂
      (fun w => (-1:ℤ)^(m-j) • ((cut (len w l j)*cut (len w (l+j) (m-j))-cut (len w l m)) •
        (W C b w j l*W C b w (m-j) (l+j)))) := by
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have ht₁ : len v l j ≤ 9 := by
      unfold len at ht ⊢
      exact (sub_le_sub_right (hv (by omega : l+(j:ℤ) ≤ l+m)) _).trans ht
    have ht₂ : len v (l+j) (m-j) ≤ 9 := by
      unfold len at ht ⊢
      rw [show (l+(j:ℤ))+(m-j:ℕ) = l+m by omega]
      exact (sub_le_sub_left (hv (by omega : l ≤ l+j)) _).trans ht
    have hW := (kernelW_formJetBound hC hM hb v hv l j ht₁).mul (kernelW_formJetBound hC hM hb v hv (l+j) (m-j) ht₂)
    have hGap := ((cd_cut l j).mul (cd_cut (l+j) (m-j))).sub (cd_cut l m)
    refine ((hW.smul hGap (by positivity : 0 ≤ (2:ℝ)^q*U^2+U) (fun L hL => gap_clockJet_bound v q hU hcut l m j L hL)).sign _).mono le_rfl le_rfl ?_
    unfold D₂ kernelJetCost
    have hpow : (j+1:ℝ)^q*((m-j:ℕ)+1:ℝ)^q ≤ (m+1:ℝ)^(2*q) := by
      rw [two_mul,pow_add]
      have h₁ : (j:ℝ) ≤ m := Nat.cast_le.mpr hj'
      have h₂ : ((m-j:ℕ):ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le _ _)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    calc _ = (4*((2:ℝ)^q)^2*((2:ℝ)^q*U^2+U)*8^m)*((j+1:ℝ)^q*((m-j:ℕ)+1:ℝ)^q) := by
          have h8 : (8:ℝ)^j*8^(m-j) = 8^m := by rw [← pow_add,Nat.add_sub_of_le hj']
          rw [← h8]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hs := FormJetBounds.sum (Finset.range (m+1)) _ (by linarith : 1 ≤ 2*A) hD₂ hterms
  have H := (hfirst.add hs).neg
  refine H.mono le_rfl le_rfl ?_
  unfold D₁ D₂ residualRCost
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one,pow_succ]
  ring_nf
  exact le_rfl

def connectionJetCost (q : ℕ) (M : ℝ) := 2*((2:ℝ)^(q+2)*M) + (2:ℝ)^(q+2)*(9*((2:ℝ)^(q+2)*M))

theorem connection_formJetBound {C : Conn G} {q : ℕ} {M : ℝ} (hC : ConnJointBound C (q+2) M) (hM : 0 ≤ M)
    {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v) (l : ℤ) (m : ℕ) (ht : len v l m ≤ 9)
    {A : ℝ} (hA : 1 ≤ A) : FormJetBounds v q A (connectionJetCost q M) (fun w => connection C b w m l) := by
  have hcost : 0 ≤ connectionJetCost q M := by unfold connectionJetCost; positivity
  refine FormJetBounds.of_bound (cd_connection C hb m l) hA hcost (fun L I hL => ?_)
  by_cases hI : I.card = 1
  · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp hI
    simp only [connection,oneForm_singleton]
    by_cases hj : j < l
    · simp only [hj,ite_true]
      rw [clockJet_add L (C.cd_endpoint hb l j) ((C.cd_logZ hb l (l+m)).pd (by simp) j)]
      have h₁ := ConnJointBound.endpoint hC hM b v l j L hb hv (by omega : L.length ≤ q+2)
      have h₂ : |clockJet L (pd j (C.logZ b l (l+m))) v| ≤ (2:ℝ)^(q+2)*(9*((2:ℝ)^(q+2)*M)) := by
        change |clockJet L (clockJet [j] (C.logZ b l (l+m))) v| ≤ _
        rw [← clockJet_append]
        exact ConnJointBound.logZ hC hM b v l (l+m) _ hb hv
          (by rw [abs_of_nonneg (sub_nonneg.mpr (hv (by omega)))]; exact ht) (by simp; omega)
      exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
    · simp only [hj,ite_false]
      exact (clockJet_const_bound L 0 v).trans (by simpa only [abs_zero] using hcost)
  · simp only [connection,oneForm_of_card_ne _ hI]
    exact (clockJet_const_bound L 0 v).trans (by simpa only [abs_zero] using hcost)

def residualRBase (q : ℕ) (U : ℝ) : ℝ := 4*(2:ℝ)^q*U+4*((2:ℝ)^q)^2*((2:ℝ)^q*U^2+U)

def residualSCost (q : ℕ) (M U : ℝ) (m : ℕ) : ℝ :=
  (1+(2:ℝ)^q*connectionJetCost q M)*residualRCost (q+1) U m +
    (m+1:ℝ)*(2*((2:ℝ)^q)^2*U*residualRBase (q+1) U)*8^m*(m+1:ℝ)^(3*q+4)

theorem kernelS_formJetBound {C : Conn G} {q : ℕ} {M : ℝ} (hC : ConnJointBound C (q+2) M) (hM : 0 ≤ M)
    {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v) (l : ℤ) (m : ℕ) (ht : len v l m ≤ 9)
    {U : ℝ} (hU : 1 ≤ U) (hcut : ∀ v i n (L : List ℤ), L.length ≤ q+1 → |clockJet L (fun w => cut (len w i n)) v| ≤ U ∧
      |clockJet L (fun w => deriv cut (len w i n)) v| ≤ U) :
    FormJetBounds v q (4*kernelJetScale (q+1) M) (residualSCost q M U m) (fun w => Kernel.S C b w m l) := by
  let A := kernelJetScale (q+1) M
  have hA : 1 ≤ A := kernelJetScale_one _ _
  let D := residualRBase (q+1) U
  have hD : 0 ≤ D := by unfold D residualRBase; positivity
  let D₀ := 2*((2:ℝ)^q)^2*U*D*8^m*(m+1:ℝ)^(3*q+4)
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hR := kernelR_formJetBound hC hM hb v hv l m ht hU hcut
  have hfirst := (hR.oldD l).mono le_rfl (by ring_nf; exact le_rfl : (2*(2*A):ℝ) ≤ 4*A) le_rfl
  have hconn := connection_formJetBound hC hM hb v hv l m ht (by linarith : 1 ≤ 2*A)
  have hsecond₀ := (hconn.mul (hR.mono (Nat.le_succ q) le_rfl le_rfl))
  have hsecond := hsecond₀.mono le_rfl (by ring_nf; exact le_rfl : (2*(2*A):ℝ) ≤ 4*A) le_rfl
  have hsigned := (hfirst.add hsecond).sign m
  have hterms (j : ℕ) (hj : j ∈ Finset.range (m+1)) : FormJetBounds v q (4*A) D₀
      (fun w => (-1:ℤ)^(m-j) • (cut (len w l j) • (W C b w j l*Kernel.R C b w (m-j) (l+j)))) := by
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have ht₁ : len v l j ≤ 9 := by
      unfold len at ht ⊢
      exact (sub_le_sub_right (hv (by omega : l+(j:ℤ) ≤ l+m)) _).trans ht
    have ht₂ : len v (l+j) (m-j) ≤ 9 := by
      unfold len at ht ⊢
      rw [show (l+(j:ℤ))+(m-j:ℕ) = l+m by omega]
      exact (sub_le_sub_left (hv (by omega : l ≤ l+j)) _).trans ht
    have hW := (kernelW_formJetBound hC hM hb v hv l j ht₁).mono (Nat.le_succ q) (by linarith : A ≤ 2*A) le_rfl
    have hR' := (kernelR_formJetBound hC hM hb v hv (l+j) (m-j) ht₂ hU hcut).mono (Nat.le_succ q) le_rfl le_rfl
    refine (((hW.mul hR').smul (cd_cut l j) (zero_le_one.trans hU) (fun L hL => (hcut v l j L (hL.trans (Nat.le_succ _))).1)).sign _).mono
      le_rfl (by ring_nf; exact le_rfl) ?_
    unfold D₀ kernelJetCost residualRCost D residualRBase
    have h₁ : (j:ℝ) ≤ m := Nat.cast_le.mpr hj'
    have h₂ : ((m-j:ℕ):ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hpow : (j+1:ℝ)^(q+1)*((m-j:ℕ)+1:ℝ)^(2*(q+1)+1) ≤ (m+1:ℝ)^(3*q+4) := by
      rw [show (m+1:ℝ)^(3*q+4) = (m+1:ℝ)^(q+1)*(m+1:ℝ)^(2*(q+1)+1) by rw [← pow_add]; congr 1; omega]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    have h8 : (8:ℝ)^j*8^(m-j) = 8^m := by rw [← pow_add,Nat.add_sub_of_le hj']
    rw [← h8]
    have hD' : 0 ≤ (2*((2:ℝ)^q)^2*U*residualRBase (q+1) U)*((8:ℝ)^j*8^(m-j)) := by unfold residualRBase; positivity
    calc _ = (2*((2:ℝ)^q)^2*U*residualRBase (q+1) U)*((8:ℝ)^j*8^(m-j))*
          ((j+1:ℝ)^(q+1)*((m-j:ℕ)+1:ℝ)^(2*(q+1)+1)) := by unfold residualRBase; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hpow hD'
  have hs := FormJetBounds.sum (Finset.range (m+1)) _ (by linarith : 1 ≤ 4*A) hD₀ hterms
  have H := hsigned.add hs
  refine H.mono le_rfl le_rfl ?_
  unfold D₀ D residualSCost
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
  ring_nf
  exact le_rfl

end Bost.Index
