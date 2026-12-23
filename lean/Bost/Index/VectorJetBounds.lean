module

public import Bost.Index.FormJetBounds
public import Bost.Index.TestJetAlgebra

@[expose] public section

noncomputable section
open Set Function
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Kernel

section Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem clockJet_cd_vector (l : List ℤ) {f : (ℤ → ℝ) → E} (hf : CD ∞ f) : CD ∞ (clockJet l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.pd (by simp) i

theorem clockJet_add_vector (l : List ℤ) {f g : (ℤ → ℝ) → E} (hf : CD ∞ f) (hg : CD ∞ g) :
    clockJet l (fun v => f v+g v) = fun v => clockJet l f v+clockJet l g v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [clockJet,ih]
    funext v
    exact pd_add ((clockJet_cd_vector l hf).of_le (by simp)) ((clockJet_cd_vector l hg).of_le (by simp)) i v

theorem clockJet_sum_vector {J : Type*} (S : Finset J) (l : List ℤ) (f : J → (ℤ → ℝ) → E) (hf : ∀ i ∈ S, CD ∞ (f i)) :
    clockJet l (fun v => ∑ i ∈ S, f i v) = fun v => ∑ i ∈ S, clockJet l (f i) v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [clockJet,ih]
    funext v
    exact pd_sum (fun j hj => (clockJet_cd_vector l (hf j hj)).of_le (by simp)) i v

theorem clockJet_zsmul_vector (l : List ℤ) (c : ℤ) {f : (ℤ → ℝ) → E} (hf : CD ∞ f) :
    clockJet l (fun v => c • f v) = fun v => c • clockJet l f v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [clockJet,ih]
    funext v
    exact pd_zsmul c ((clockJet_cd_vector l hf).of_le (by simp)) i v

theorem clockJet_sign_vector (l : List ℤ) (n : ℕ) {f : (ℤ → ℝ) → E} (hf : CD ∞ f) (v : ℤ → ℝ) :
    ‖clockJet l (fun v => (-1:ℤ)^n • f v) v‖ = ‖clockJet l f v‖ := by
  rw [clockJet_zsmul_vector l _ hf]
  rcases neg_one_pow_eq_or ℤ n with h | h <;> simp [h]

theorem clockJet_smul_bound (l : List ℤ) (v : ℤ → ℝ) {f : (ℤ → ℝ) → ℝ} {g : (ℤ → ℝ) → E}
    (hf : CD ∞ f) (hg : CD ∞ g) {A B : ℝ} (hA : 0 ≤ A) (_ : 0 ≤ B)
    (hF : ∀ k : List ℤ, k.length ≤ l.length → |clockJet k f v| ≤ A)
    (hG : ∀ k : List ℤ, k.length ≤ l.length → ‖clockJet k g v‖ ≤ B) :
    ‖clockJet l (fun w => f w • g w) v‖ ≤ (2:ℝ)^l.length*(A*B) := by
  induction l using List.reverseRecOn generalizing f g with
  | nil =>
    simp only [clockJet,List.length_nil,pow_zero,one_mul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hF [] (by simp)) (hG [] (by simp)) (norm_nonneg _) hA
  | append_singleton l i ih =>
    have he : Gr.pd i (fun w => f w • g w) = fun w => Gr.pd i f w • g w+f w • Gr.pd i g w :=
      funext fun w => (pd_smul (hf.of_le (by simp)) (hg.of_le (by simp)) i w).trans (add_comm _ _)
    rw [clockJet_append]
    change ‖clockJet l (Gr.pd i (fun w => f w • g w)) v‖ ≤ _
    rw [he,clockJet_add_vector l ((hf.pd (by simp) i).smul hg) (hf.smul (hg.pd (by simp) i))]
    have hsup (k : List ℤ) (hk : k.length ≤ l.length) : |clockJet k f v| ≤ A := hF k (by simp; omega)
    have hsup' (k : List ℤ) (hk : k.length ≤ l.length) : ‖clockJet k g v‖ ≤ B := hG k (by simp; omega)
    have hpd (k : List ℤ) (hk : k.length ≤ l.length) : |clockJet k (Gr.pd i f) v| ≤ A := by
      rw [← show clockJet [i] f = Gr.pd i f from rfl,← clockJet_append]
      exact hF (k++[i]) (by simpa using hk)
    have hpd' (k : List ℤ) (hk : k.length ≤ l.length) : ‖clockJet k (Gr.pd i g) v‖ ≤ B := by
      rw [← show clockJet [i] g = Gr.pd i g from rfl,← clockJet_append]
      exact hG (k++[i]) (by simpa using hk)
    refine (norm_add_le _ _).trans ((add_le_add (ih (hf.pd (by simp) i) hg hpd hsup')
      (ih hf (hg.pd (by simp) i) hsup hpd')).trans_eq ?_)
    simp only [List.length_append,List.length_singleton,pow_succ]
    ring

theorem clockJet_shift (l : List ℤ) (m : ℤ) {f : (ℤ → ℝ) → E} (hf : CD ∞ f) (v : ℤ → ℝ) :
    clockJet l (fun w => f (w ∘ Reidx.shift m)) v = clockJet (l.map (· - m)) f (v ∘ Reidx.shift m) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    simp only [clockJet,List.map_cons]
    rw [show clockJet l (fun w => f (w ∘ Reidx.shift m)) = fun v => clockJet (l.map (·-m)) f (v ∘ Reidx.shift m) from funext ih]
    rw [pd_pull ((clockJet_cd_vector _ hf).of_le (by simp))]
    have h : (Reidx.shift m).fib i = {i-m} := by
      ext j
      rw [Reidx.mem_fib,Finset.mem_singleton,Reidx.shift_apply]
      omega
    rw [h,Finset.sum_singleton]
end Scalar

section Form
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def VectorFormJetBounds (v : ℤ → ℝ) (q : ℕ) (B D : ℝ) (f : (ℤ → ℝ) → Gr A) : Prop :=
  GCD ∞ f ∧ 1 ≤ B ∧ 0 ≤ D ∧ ∀ (L : List ℤ) (I : Finset ℤ), L.length ≤ q →
    ‖clockJet L (fun w => f w I) v‖ ≤ D*(degreeBase B I.card)^I.card

namespace VectorFormJetBounds
variable {v : ℤ → ℝ} {q q' : ℕ} {B D E F : ℝ} {f g : (ℤ → ℝ) → Gr A}

theorem mono (hf : VectorFormJetBounds v q B D f) (hq : q' ≤ q) (hB : B ≤ E) (hD : D ≤ F) :
    VectorFormJetBounds v q' E F f := by
  obtain ⟨hf,hB₀,hD₀,h⟩ := hf
  refine ⟨hf,hB₀.trans hB,hD₀.trans hD,fun L I hL => (h L I (hL.trans hq)).trans ?_⟩
  have he : degreeBase B I.card ≤ degreeBase E I.card := by unfold degreeBase; gcongr
  exact mul_le_mul hD (pow_le_pow_left₀ (by unfold degreeBase; positivity) he _) (by unfold degreeBase; positivity) (hD₀.trans hD)

theorem add (hf : VectorFormJetBounds v q B D f) (hg : VectorFormJetBounds v q B E g) : VectorFormJetBounds v q B (D+E) (fun w => f w+g w) := by
  obtain ⟨hf,hB,hD,hbd⟩ := hf
  obtain ⟨hg,_,hE,hbe⟩ := hg
  refine ⟨hf.add hg,hB,add_nonneg hD hE,fun L I hL => ?_⟩
  simp only [Gr.add_apply]
  rw [clockJet_add_vector L (hf I) (hg I),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hbd L I hL) (hbe L I hL))

theorem scalar_mul {a : GrassFunction} (ha : FormJetBounds v q B D a) (hf : VectorFormJetBounds v q B E f) :
    VectorFormJetBounds v q (2*B) ((2:ℝ)^q*(D*E)) (fun w => mapHom (algebraMap ℝ A) (a w)*f w) := by
  obtain ⟨ha,hB,hD,h⟩ := ha
  obtain ⟨hf,_,hE,h'⟩ := hf
  refine ⟨(ha.mapHom _ (continuous_algebraMap ℝ A)).mul hf,by linarith,by positivity,fun L I hL => ?_⟩
  simp only [Gr.mul_apply,mapHom_apply,← Algebra.smul_def]
  let gJ (J : Finset ℤ) (w : ℤ → ℝ) := (-1:ℤ)^Gr.inv J (I \ J) • (a w J • f w (I \ J))
  have hgcd (J : Finset ℤ) : CD ∞ (gJ J) := ((ha J).smul (hf (I \ J))).zsmul _
  change ‖clockJet L (fun w => ∑ J ∈ I.powerset, gJ J w) v‖ ≤ _
  rw [clockJet_sum_vector I.powerset L gJ (fun J _ => hgcd J)]
  have hbase (J : Finset ℤ) : 0 ≤ degreeBase B J.card := by unfold degreeBase; positivity
  let M := degreeBase B I.card
  have hM : 0 ≤ M := hbase I
  have ht (J : Finset ℤ) (hJ : J ∈ I.powerset) : ‖clockJet L (gJ J) v‖ ≤ ((2:ℝ)^q*(D*E))*M^I.card := by
    have hsub := Finset.mem_powerset.mp hJ
    have hD' : 0 ≤ D*M^J.card := by positivity
    have hE' : 0 ≤ E*M^(I \ J).card := by positivity
    have hs (K : Finset ℤ) (hK : K ⊆ I) : degreeBase B K.card ≤ M := degreeBase_mono (zero_le_one.trans hB) (Finset.card_le_card hK)
    have ha' (K : List ℤ) (hK : K.length ≤ L.length) : |clockJet K (fun w => a w J) v| ≤ D*M^J.card :=
      (h K J (hK.trans hL)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hbase J) (hs J hsub) _) hD)
    have hf' (K : List ℤ) (hK : K.length ≤ L.length) : ‖clockJet K (fun w => f w (I \ J)) v‖ ≤ E*M^(I \ J).card :=
      (h' K _ (hK.trans hL)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hbase _) (hs _ Finset.sdiff_subset) _) hE)
    rw [show ‖clockJet L (gJ J) v‖ = ‖clockJet L (fun w => a w J • f w (I \ J)) v‖ from clockJet_sign_vector L _ ((ha J).smul (hf _)) v]
    refine (clockJet_smul_bound L v (ha J) (hf _) hD' hE' ha' hf').trans ?_
    have hpow : (D*M^J.card)*(E*M^(I \ J).card) = (D*E)*M^I.card := by
      rw [mul_mul_mul_comm,← pow_add,add_comm J.card,Finset.card_sdiff_add_card_eq_card hsub]
    rw [hpow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hL) (mul_nonneg hD hE)) (pow_nonneg hM _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ht).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  unfold M degreeBase
  rw [mul_assoc (2:ℝ) B,mul_pow]
  ring

theorem smul (hf : VectorFormJetBounds v q B D f) {a : (ℤ → ℝ) → ℝ} (ha : CD ∞ a) (hE : 0 ≤ E)
    (h : ∀ L : List ℤ, L.length ≤ q → |clockJet L a v| ≤ E) :
    VectorFormJetBounds v q B ((2:ℝ)^q*(E*D)) (fun w => a w • f w) := by
  obtain ⟨hf,hB,hD,hf'⟩ := hf
  refine ⟨hf.smul ha,hB,by positivity,fun L I hL => ?_⟩
  simp only [Gr.smul_apply]
  let M := degreeBase B I.card ^ I.card
  have hM : 0 ≤ M := by unfold M degreeBase; positivity
  refine (clockJet_smul_bound L v ha (hf I) hE (mul_nonneg hD hM) (fun K hK => h K (hK.trans hL))
    (fun K hK => hf' K I (hK.trans hL))).trans ?_
  rw [← mul_assoc E D M,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hL) (mul_nonneg hE hD)) hM

theorem d (hf : VectorFormJetBounds v (q+1) B D f) :
    VectorFormJetBounds v q (2*B) D (Gr.d f) := by
  obtain ⟨hf,hB,hD,h⟩ := hf
  refine ⟨hf.d (by simp),by linarith,hD,fun L I hL => ?_⟩
  simp only [Gr.d_apply]
  have ht (j : ℤ) (hj : j ∈ I) : ‖clockJet L (fun w => (-1:ℤ)^(I.filter (· < j)).card • pd j (fun x => f x (I.erase j)) w) v‖ ≤ D*(degreeBase B I.card)^I.card := by
    rw [clockJet_sign_vector L _ ((hf _).pd (by simp) j)]
    change ‖clockJet L (clockJet [j] (fun x => f x (I.erase j))) v‖ ≤ _
    rw [← clockJet_append]
    have he : (I.erase j).card ≤ I.card := Finset.card_le_card (Finset.erase_subset _ _)
    have hB' : 1 ≤ degreeBase B I.card := one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num))
    refine (h _ _ (by simpa using hL)).trans (mul_le_mul_of_nonneg_left ?_ hD)
    exact (pow_le_pow_left₀ (by unfold degreeBase; positivity) (degreeBase_mono (zero_le_one.trans hB) he) _).trans (pow_le_pow_right₀ hB' he)
  rw [clockJet_sum_vector I L _ (fun j _ => ((hf _).pd (by simp) j).zsmul _)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ht).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  have hI : (I.card:ℝ) ≤ (2:ℝ)^I.card := by exact_mod_cast (Nat.lt_two_pow_self (n := I.card)).le
  calc
    _ ≤ (2:ℝ)^I.card*(D*(degreeBase B I.card)^I.card) := mul_le_mul_of_nonneg_right hI (by unfold degreeBase; positivity)
    _ = _ := by unfold degreeBase; rw [mul_assoc (2:ℝ) B,mul_pow]; ring

theorem pull_shift {m : ℤ} (hf : VectorFormJetBounds (v ∘ Reidx.shift m) q B D f) :
    VectorFormJetBounds v q B D (pull (Reidx.shift m) f) := by
  obtain ⟨hf,hB,hD,h⟩ := hf
  refine ⟨hf.pull _,hB,hD,fun L I hL => ?_⟩
  simp only [pull,push_shift_apply]
  rw [clockJet_shift L m (hf _)]
  have hcard : (I.image (·-m)).card = I.card := Finset.card_image_of_injective _ (by intro x y h; change x-m=y-m at h; omega)
  simpa only [hcard] using h (L.map (·-m)) (I.image (·-m)) (by simpa using hL)

end VectorFormJetBounds
end Form
theorem FormJetBounds.pull_shift {v : ℤ → ℝ} {q : ℕ} {B D : ℝ} {f : GrassFunction} {m : ℤ}
    (hf : FormJetBounds (v ∘ Reidx.shift m) q B D f) : FormJetBounds v q B D (pull (Reidx.shift m) f) := by
  have h := (show VectorFormJetBounds (v ∘ Reidx.shift m) q B D f from by
    simpa only [VectorFormJetBounds,FormJetBounds,Real.norm_eq_abs] using hf).pull_shift
  simpa only [VectorFormJetBounds,FormJetBounds,Real.norm_eq_abs] using h

theorem FormJetBounds.d {v : ℤ → ℝ} {q : ℕ} {B E : ℝ} {f : GrassFunction}
    (hf : FormJetBounds v (q+1) B E f) : FormJetBounds v q (2*B) E (Gr.d f) := by
  have h := (show VectorFormJetBounds v (q+1) B E f from by
    simpa only [VectorFormJetBounds,FormJetBounds,Real.norm_eq_abs] using hf).d
  simpa only [VectorFormJetBounds,FormJetBounds,Real.norm_eq_abs] using h

end Bost.Index
