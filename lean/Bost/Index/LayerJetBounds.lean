module

public import Bost.Index.JetBounds
public import Bost.LocallyCompact.CosetLayerJetBounds

@[expose] public section

noncomputable section
open Set Function MeasureTheory
open scoped ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Cn Bost.LocallyCompact

def clockJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List ℤ → ((ℤ → ℝ) → E) → (ℤ → ℝ) → E
  | [], f => f
  | i::l, f => Gr.pd i (clockJet l f)

theorem clockJet_cd (l : List ℤ) {f : (ℤ → ℝ) → ℝ} (hf : CD ∞ f) :
    CD ∞ (clockJet l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.pd (by simp) i

theorem clockJet_add (l : List ℤ) {f g : (ℤ → ℝ) → ℝ} (hf : CD ∞ f) (hg : CD ∞ g) :
    clockJet l (fun v => f v+g v) = fun v => clockJet l f v+clockJet l g v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [clockJet,ih]
    funext v
    exact pd_add ((clockJet_cd l hf).of_le (by simp)) ((clockJet_cd l hg).of_le (by simp)) i v

theorem clockJet_neg (l : List ℤ) (f : (ℤ → ℝ) → ℝ) :
    clockJet l (fun v => -f v) = fun v => -clockJet l f v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [clockJet,ih]
    funext v
    exact pd_neg _ _ _

theorem clockJet_sub (l : List ℤ) {f g : (ℤ → ℝ) → ℝ} (hf : CD ∞ f) (hg : CD ∞ g) :
    clockJet l (fun v => f v-g v) = fun v => clockJet l f v-clockJet l g v := by
  simp only [sub_eq_add_neg,clockJet_add l hf hg.neg,clockJet_neg]

theorem clockJet_mul_const (l : List ℤ) (c : ℝ) {f : (ℤ → ℝ) → ℝ} (hf : CD ∞ f) :
    clockJet l (fun v => c*f v) = fun v => c*clockJet l f v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [clockJet,ih]
    funext v
    rw [pd_mul (CD.const _) ((clockJet_cd l hf).of_le (by simp)),pd_const,zero_mul,zero_add]

abbrev BilAxes := List Var.Axis × List Var.Axis

end Bost.Index
