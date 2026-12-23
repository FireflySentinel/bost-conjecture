module

public import Bost.KDefs
public import Bost.WordLen

@[expose] public section

open scoped BigOperators ENNReal unitInterval

noncomputable section

namespace Bost

variable {H : Type*} [Group H]

open Classical in
def wordVal {R : Type*} [NormedRing R] (p : H → R) (l : List H) : Ell1 H R :=
  Ell1.single l.prod (l.map p).prod

abbrev WordKer (H : Type*) (S : Type*) := List H → Matrix S S ℝ

variable {S : Type*} [Fintype S]

def WordKer.eval {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (κ : WordKer H S) (p : H → R) :
    Matrix S S (Ell1 H R) := fun i j => ∑' l, κ l i j • wordVal p l

def WordKer.rowSum (κ : WordKer H S) (A : H → ℝ≥0∞) (i : S) : ℝ≥0∞ :=
  ∑' l : List H, ∑ j, ‖κ l i j‖ₑ * (l.map A).prod

def dist1 (x y : EFin H) : ℝ := ∑ᶠ h, |x.1 h - y.1 h|

attribute [local instance] Matrix.linftyOpNormedRing

structure TransferData (L : WordLen H) (a M : ℝ) (N K : ℕ) (ε : ℝ) where
  S : Type
  [fin : Fintype S]
  [dec : DecidableEq S]
  pt : S
  ref : S → Prop
  pt_not_ref : ¬ ref pt
  z : S → EFin H
  card_supp : ∀ i, (z i).1.support.ncard ≤ N
  κ : I → WordKer H S
  Λ : ℝ
  two_le : 2 ≤ Λ
  Λ₁ : ℝ
  bound : ∀ s i (A : H → ℝ≥0∞), ∑' g, A g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M →
    (κ s).rowSum A i ≤ ENNReal.ofReal Λ₁
  cont : ∀ s₀ i (A : H → ℝ≥0∞), ∑' g, A g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M →
    Filter.Tendsto (fun s => WordKer.rowSum (fun l => κ s l - κ s₀ l) A i) (nhds s₀) (nhds 0)
  norm_le : ∀ (s : I) (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (_ : ‖(1 : R)‖ ≤ 1) (p : Ell1 H R), p * p = p →
    ∑' g, ‖p g‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M → ‖(κ s).eval p‖ ≤ Λ
  almost_idem : ∀ (s : I) (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (_ : ‖(1 : R)‖ ≤ 1) (p : Ell1 H R), p * p = p →
    ∑' g, ‖p g‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M →
    ‖(κ s).eval p * (κ s).eval p - (κ s).eval p‖ ≤ (Λ ^ K)⁻¹
  start_nil : ∀ i j, κ 0 [] i j = open Classical in if i = j ∧ ref i then 1 else 0
  start_single : ∀ g i j, κ 0 [g] i j = if i = pt ∧ j = pt then 1 else 0
  start_long : ∀ g h l, κ 0 (g :: h :: l) = 0
  prop : ∀ l i j, κ 1 l i j ≠ 0 → dist1 (z i) (l.prod • z j) ≤ ε

attribute [instance] TransferData.fin TransferData.dec

def TransferStatement (L : WordLen H) : Prop :=
  ∀ a M : ℝ, 0 < a → ∃ N : ℕ, ∀ (K : ℕ) (ε : ℝ), 0 < ε → Nonempty (TransferData L a M N K ε)

def TransferWeak (L : WordLen H) : Prop :=
  ∀ a M : ℝ, 0 < a → ∃ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ T : TransferData L a M N 20 ε, 4 ≤ T.Λ

end Bost
