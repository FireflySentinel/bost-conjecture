import Bost.KDefs
import Bost.WordLen

/-!
# Statement of the transfer theorem

`H` is a group with a proper length function of at most exponential growth. A *word kernel* on a finite
set `S` is a family of real `S × S` matrices indexed by words in `H`. It is evaluated on
`p ∈ ℓ¹(H; R)` by `∑ l, κ l ⊗ (∏_{g ∈ l} p g) δ_{∏ l}`.
-/

open scoped BigOperators ENNReal unitInterval

noncomputable section

namespace Bost

variable {H : Type*} [Group H]

open Classical in
/-- `(∏_{g ∈ l} p g) δ_{∏ l}`. -/
def wordVal {R : Type*} [NormedRing R] (p : H → R) (l : List H) : Ell1 H R :=
  Ell1.single l.prod (l.map p).prod

/-- A word kernel. -/
abbrev WordKer (H : Type*) (S : Type*) := List H → Matrix S S ℝ

variable {S : Type*} [Fintype S]

/-- Evaluation of a word kernel. -/
def WordKer.eval {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (κ : WordKer H S) (p : H → R) :
    Matrix S S (Ell1 H R) := fun i j => ∑' l, κ l i j • wordVal p l

/-- The row sum of a word kernel in the row `i`, for a scalar majorant `A`. -/
def WordKer.rowSum (κ : WordKer H S) (A : H → ℝ≥0∞) (i : S) : ℝ≥0∞ :=
  ∑' l : List H, ∑ j, ‖κ l i j‖ₑ * (l.map A).prod

/-- The `ℓ¹` distance of two finitely supported vectors. -/
def dist1 (x y : EFin H) : ℝ := ∑ᶠ h, |x.1 h - y.1 h|

attribute [local instance] Matrix.linftyOpNormedRing

/-- The output of the transfer construction: a homotopy `κ s`, `s ∈ [0,1]`, of word kernels which
are almost idempotent on idempotents `p`, starts at `p` and ends at a kernel of small propagation. -/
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
  /-- bound for the operator norm on idempotents; it is bounded away from `1` because `K` is chosen first -/
  Λ : ℝ
  two_le : 2 ≤ Λ
  /-- bound for the absolute row sums; it is only used for summability and continuity -/
  Λ₁ : ℝ
  /-- (T1) -/
  bound : ∀ s i (A : H → ℝ≥0∞), ∑' g, A g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M →
    (κ s).rowSum A i ≤ ENNReal.ofReal Λ₁
  /-- (T2) -/
  cont : ∀ s₀ i (A : H → ℝ≥0∞), ∑' g, A g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M →
    Filter.Tendsto (fun s => WordKer.rowSum (fun l => κ s l - κ s₀ l) A i) (nhds s₀) (nhds 0)
  /-- (T3), the norm -/
  norm_le : ∀ (s : I) (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (_ : ‖(1 : R)‖ ≤ 1) (p : Ell1 H R), p * p = p →
    ∑' g, ‖p g‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M → ‖(κ s).eval p‖ ≤ Λ
  /-- (T3), the defect -/
  almost_idem : ∀ (s : I) (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (_ : ‖(1 : R)‖ ≤ 1) (p : Ell1 H R), p * p = p →
    ∑' g, ‖p g‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M →
    ‖(κ s).eval p * (κ s).eval p - (κ s).eval p‖ ≤ (Λ ^ K)⁻¹
  /-- (T4) -/
  start_nil : ∀ i j, κ 0 [] i j = open Classical in if i = j ∧ ref i then 1 else 0
  start_single : ∀ g i j, κ 0 [g] i j = if i = pt ∧ j = pt then 1 else 0
  start_long : ∀ g h l, κ 0 (g :: h :: l) = 0
  /-- (T5) -/
  prop : ∀ l i j, κ 1 l i j ≠ 0 → dist1 (z i) (l.prod • z j) ≤ ε

attribute [instance] TransferData.fin TransferData.dec

/-- The statement of the transfer theorem: the bound `N` on the supports of the labels depends only on
the moment bound, whereas the order `K` of almost idempotency and the propagation `ε` are arbitrary. -/
def TransferStatement (L : WordLen H) : Prop :=
  ∀ a M : ℝ, 0 < a → ∃ N : ℕ, ∀ (K : ℕ) (ε : ℝ), 0 < ε → Nonempty (TransferData L a M N K ε)

/-- The version of `TransferStatement` proved directly by the analysis: the order of almost
idempotency is fixed, and the norm bound is at least `4`. -/
def TransferWeak (L : WordLen H) : Prop :=
  ∀ a M : ℝ, 0 < a → ∃ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ T : TransferData L a M N 20 ε, 4 ≤ T.Λ

end Bost
