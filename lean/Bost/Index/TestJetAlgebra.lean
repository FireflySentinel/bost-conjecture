module

public import Bost.Index.ConnJetBounds

@[expose] public section

noncomputable section
open Set Function
open scoped ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr

theorem clockJet_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l₁ l₂ : List ℤ) (f : (ℤ → ℝ) → E) :
    clockJet (l₁++l₂) f = clockJet l₁ (clockJet l₂ f) := by
  induction l₁ with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,clockJet,ih]

theorem clockJet_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : List ℤ) {f : (ℤ → ℝ) → ℝ} (hf : CD ∞ f) (e : E) :
    clockJet l (fun w => f w • e) = fun w => (clockJet l f w) • e := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [clockJet,ih]
    funext w
    rw [pd_smul ((clockJet_cd l hf).of_le (by simp)) (CD.const _),pd_const,smul_zero,zero_add]

theorem clockJet_const_bound (l : List ℤ) (a : ℝ) (v : ℤ → ℝ) :
    |clockJet l (fun _ => a) v| ≤ |a| := by
  have h (l : List ℤ) (hl : l ≠ []) : clockJet l (fun _ => a) = 0 := by
    induction l with
    | nil => contradiction
    | cons i l ih =>
      cases l with
      | nil => funext v; exact pd_const i a v
      | cons j l =>
        have he := ih (by simp : j::l ≠ [])
        change Gr.pd i (clockJet (j::l) (fun _ => a)) = 0
        rw [he]
        funext v
        exact pd_const i (0:ℝ) v
  by_cases he : l = []
  · subst l; exact le_rfl
  · rw [h l he]; simp

theorem clockJet_mul_bound (l : List ℤ) (v : ℤ → ℝ) {f g : (ℤ → ℝ) → ℝ}
    (hf : CD ∞ f) (hg : CD ∞ g) {A B : ℝ} (hA : 0 ≤ A) (_ : 0 ≤ B)
    (hF : ∀ k : List ℤ, k.length ≤ l.length → |clockJet k f v| ≤ A)
    (hG : ∀ k : List ℤ, k.length ≤ l.length → |clockJet k g v| ≤ B) :
    |clockJet l (fun w => f w*g w) v| ≤ (2:ℝ)^l.length*(A*B) := by
  induction l using List.reverseRecOn generalizing f g with
  | nil =>
    simp only [clockJet,List.length_nil,pow_zero,one_mul,abs_mul]
    exact mul_le_mul (hF [] (by simp)) (hG [] (by simp)) (abs_nonneg _) hA
  | append_singleton l i ih =>
    have he : Gr.pd i (fun w => f w*g w) = fun w => Gr.pd i f w*g w+f w*Gr.pd i g w :=
      funext fun w => pd_mul (hf.of_le (by simp)) (hg.of_le (by simp)) i w
    rw [clockJet_append]
    change |clockJet l (Gr.pd i (fun w => f w*g w)) v| ≤ _
    rw [he,clockJet_add l ((hf.pd (by simp) i).mul hg) (hf.mul (hg.pd (by simp) i))]
    have hsup (k : List ℤ) (hk : k.length ≤ l.length) : |clockJet k f v| ≤ A :=
      hF k (by simp; omega)
    have hsup' (k : List ℤ) (hk : k.length ≤ l.length) : |clockJet k g v| ≤ B :=
      hG k (by simp; omega)
    have hpd (k : List ℤ) (hk : k.length ≤ l.length) : |clockJet k (Gr.pd i f) v| ≤ A := by
      rw [← show clockJet [i] f = Gr.pd i f from rfl,← clockJet_append]
      exact hF (k++[i]) (by simpa using hk)
    have hpd' (k : List ℤ) (hk : k.length ≤ l.length) : |clockJet k (Gr.pd i g) v| ≤ B := by
      rw [← show clockJet [i] g = Gr.pd i g from rfl,← clockJet_append]
      exact hG (k++[i]) (by simpa using hk)
    refine (abs_add_le _ _).trans ((add_le_add (ih (hf.pd (by simp) i) hg hpd hsup')
      (ih hf (hg.pd (by simp) i) hsup hpd')).trans_eq ?_)
    simp only [List.length_append,List.length_singleton,pow_succ]
    ring

end Bost.Index
