module

public import Bost.Index.CutoffJetBounds

@[expose] public section

noncomputable section
open Set Function
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Kernel

def FormJetBounds (v : ℤ → ℝ) (q : ℕ) (A D : ℝ) (f : GrassFunction) : Prop :=
  GCD ∞ f ∧ 1 ≤ A ∧ 0 ≤ D ∧ ∀ (L : List ℤ) (I : Finset ℤ), L.length ≤ q →
    |clockJet L (fun w => f w I) v| ≤ D*(degreeBase A I.card)^I.card

namespace FormJetBounds

variable {v : ℤ → ℝ} {q q' : ℕ} {A B D E : ℝ} {f g : GrassFunction}

theorem mono (hf : FormJetBounds v q A D f) (hq : q' ≤ q) (hA : A ≤ B) (hD : D ≤ E) :
    FormJetBounds v q' B E f := by
  obtain ⟨hf,hA₀,hD₀,h⟩ := hf
  refine ⟨hf,hA₀.trans hA,hD₀.trans hD,fun L I hL => (h L I (hL.trans hq)).trans ?_⟩
  have he : degreeBase A I.card ≤ degreeBase B I.card := by unfold degreeBase; gcongr
  exact mul_le_mul hD (pow_le_pow_left₀ (by unfold degreeBase; positivity) he _) (by unfold degreeBase; positivity) (hD₀.trans hD)

theorem of_bound (hf : GCD ∞ f) (hA : 1 ≤ A) (hD : 0 ≤ D)
    (h : ∀ (L : List ℤ) (I : Finset ℤ), L.length ≤ q → |clockJet L (fun w => f w I) v| ≤ D) :
    FormJetBounds v q A D f := by
  refine ⟨hf,hA,hD,fun L I hL => (h L I hL).trans ?_⟩
  have h₁ : 1 ≤ degreeBase A I.card := one_le_mul_of_one_le_of_one_le hA
    (Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num))
  exact le_mul_of_one_le_right hD (one_le_pow₀ h₁)

theorem add (hf : FormJetBounds v q A D f) (hg : FormJetBounds v q A E g) : FormJetBounds v q A (D+E) (fun w => f w+g w) := by
  obtain ⟨hf,hA,hD,hbd⟩ := hf
  obtain ⟨hg,_,hE,hbe⟩ := hg
  refine ⟨hf.add hg,hA,add_nonneg hD hE,fun L I hL => ?_⟩
  simp only [Gr.add_apply]
  rw [clockJet_add L (hf I) (hg I),add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hbd L I hL) (hbe L I hL))

theorem neg (hf : FormJetBounds v q A D f) : FormJetBounds v q A D (fun w => -f w) := by
  obtain ⟨hf,hA,hD,hbd⟩ := hf
  refine ⟨hf.neg,hA,hD,fun L I hL => ?_⟩
  simp only [Gr.neg_apply,clockJet_neg,abs_neg]
  exact hbd L I hL

theorem sub (hf : FormJetBounds v q A D f) (hg : FormJetBounds v q A E g) : FormJetBounds v q A (D+E) (fun w => f w-g w) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sign (hf : FormJetBounds v q A D f) (n : ℕ) : FormJetBounds v q A D (fun w => (-1:ℤ)^n • f w) := by
  obtain ⟨hf,hA,hD,hbd⟩ := hf
  refine ⟨hf.zsmul _,hA,hD,fun L I hL => ?_⟩
  simp only [Gr.smul_apply,clockJet_sign L n (hf I)]
  exact hbd L I hL

theorem mul (hf : FormJetBounds v q A D f) (hg : FormJetBounds v q A E g) :
    FormJetBounds v q (2*A) ((2:ℝ)^q*(D*E)) (fun w => f w*g w) := by
  obtain ⟨hf,hA,hD,h⟩ := hf
  obtain ⟨hg,_,hE,h'⟩ := hg
  refine ⟨hf.mul hg,by linarith,by positivity,fun L I hL => ?_⟩
  simp only [Gr.mul_apply]
  let gJ (J : Finset ℤ) (w : ℤ → ℝ) := (-1:ℤ)^Gr.inv J (I \ J) • (f w J*g w (I \ J))
  change |clockJet L (fun w => ∑ J ∈ I.powerset, gJ J w) v| ≤ _
  rw [clockJet_sum I.powerset L gJ (fun J _ => ((hf J).mul (hg (I \ J))).zsmul _)]
  have hbase (J : Finset ℤ) : 0 ≤ degreeBase A J.card := by unfold degreeBase; positivity
  let M := degreeBase A I.card
  have hM : 0 ≤ M := hbase I
  have ht (J : Finset ℤ) (hJ : J ∈ I.powerset) : |clockJet L (gJ J) v| ≤ ((2:ℝ)^q*(D*E))*M^I.card := by
    have hsub := Finset.mem_powerset.mp hJ
    have hD' : 0 ≤ D*M^J.card := by positivity
    have hE' : 0 ≤ E*M^(I \ J).card := by positivity
    have hs (K : Finset ℤ) (hK : K ⊆ I) : degreeBase A K.card ≤ M := degreeBase_mono (zero_le_one.trans hA) (Finset.card_le_card hK)
    have hf' (K : List ℤ) (hK : K.length ≤ L.length) : |clockJet K (fun w => f w J) v| ≤ D*M^J.card :=
      (h K J (hK.trans hL)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hbase J) (hs J hsub) _) hD)
    have hg' (K : List ℤ) (hK : K.length ≤ L.length) : |clockJet K (fun w => g w (I \ J)) v| ≤ E*M^(I \ J).card :=
      (h' K _ (hK.trans hL)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hbase _) (hs _ Finset.sdiff_subset) _) hE)
    rw [show |clockJet L (gJ J) v| = |clockJet L (fun w => f w J*g w (I \ J)) v| from clockJet_sign L _ ((hf J).mul (hg _)) v]
    refine (clockJet_mul_bound L v (hf J) (hg _) hD' hE' hf' hg').trans ?_
    have hpow : (D*M^J.card)*(E*M^(I \ J).card) = (D*E)*M^I.card := by
      rw [mul_mul_mul_comm,← pow_add,add_comm J.card,Finset.card_sdiff_add_card_eq_card hsub]
    rw [hpow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hL) (mul_nonneg hD hE)) (pow_nonneg hM _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  unfold M degreeBase
  rw [mul_assoc (2:ℝ) A,mul_pow]
  ring

theorem smul (hf : FormJetBounds v q A D f) {u : (ℤ → ℝ) → ℝ} (hu : CD ∞ u) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ L : List ℤ, L.length ≤ q → |clockJet L u v| ≤ B) :
    FormJetBounds v q A ((2:ℝ)^q*(B*D)) (fun w => u w • f w) := by
  obtain ⟨hf,hA,hD,hf'⟩ := hf
  refine ⟨hf.smul hu,hA,by positivity,fun L I hL => ?_⟩
  simp only [Gr.smul_apply,smul_eq_mul]
  let M := degreeBase A I.card ^ I.card
  have hM : 0 ≤ M := by unfold M degreeBase; positivity
  refine (clockJet_mul_bound L v hu (hf I) hB (mul_nonneg hD hM) (fun K hK => h K (hK.trans hL))
    (fun K hK => hf' K I (hK.trans hL))).trans ?_
  rw [← mul_assoc B D M,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hL) (mul_nonneg hB hD)) hM

theorem sum {J : Type*} (S : Finset J) (u : J → GrassFunction) (hA : 1 ≤ A) (hD : 0 ≤ D)
    (h : ∀ j ∈ S, FormJetBounds v q A D (u j)) :
    FormJetBounds v q A ((S.card:ℝ)*D) (fun w => ∑ j ∈ S, u j w) := by
  refine ⟨GCD.sum (fun j hj => (h j hj).1),hA,by positivity,fun L I hL => ?_⟩
  simp only [Gr.sum_apply]
  rw [clockJet_sum S L _ (fun j hj => (h j hj).1 I)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj => (h j hj).2.2.2 L I hL).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]

theorem oldD (hf : FormJetBounds v (q+1) A D f) (i : ℤ) :
    FormJetBounds v q (2*A) D (Gr.oldD i f) := by
  obtain ⟨hf,hA,hD,h⟩ := hf
  refine ⟨Kernel.cd_oldD hf i,by linarith,hD,fun L I hL => ?_⟩
  simp only [Gr.oldD,Gr.mk_apply]
  let T := I.filter (· < i)
  have ht (j : ℤ) (hj : j ∈ T) : |clockJet L (fun w => (-1:ℤ)^(I.filter (· < j)).card • pd j (fun x => f x (I.erase j)) w) v| ≤ D*(degreeBase A I.card)^I.card := by
    rw [clockJet_sign L _ ((hf _).pd (by simp) j)]
    change |clockJet L (clockJet [j] (fun x => f x (I.erase j))) v| ≤ _
    rw [← clockJet_append]
    have he : (I.erase j).card ≤ I.card := Finset.card_le_card (Finset.erase_subset _ _)
    have hA' : 1 ≤ degreeBase A I.card := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num))
    refine (h _ _ (by simpa using hL)).trans (mul_le_mul_of_nonneg_left ?_ hD)
    exact (pow_le_pow_left₀ (by unfold degreeBase; positivity) (degreeBase_mono (zero_le_one.trans hA) he) _).trans (pow_le_pow_right₀ hA' he)
  rw [clockJet_sum T L _ (fun j _ => ((hf _).pd (by simp) j).zsmul _)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  have hT : (T.card:ℝ) ≤ (2:ℝ)^I.card := by
    have hh : (T.card:ℝ) ≤ (I.card:ℝ) := by exact_mod_cast Finset.card_filter_le I (· < i)
    exact hh.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := I.card)).le)
  calc _ ≤ (2:ℝ)^I.card*(D*(degreeBase A I.card)^I.card) := mul_le_mul_of_nonneg_right hT (by unfold degreeBase; positivity)
       _ = _ := by unfold degreeBase; rw [mul_assoc (2:ℝ) A,mul_pow]; ring

end FormJetBounds
end Bost.Index
