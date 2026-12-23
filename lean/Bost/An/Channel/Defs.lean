module

public import Bost.Transfer

@[expose] public section

open scoped BigOperators ContDiff
open MeasureTheory

noncomputable section

namespace Bost.An

variable {H : Type*} [Group H]

def tent (r s : ℝ) : ℝ := min 1 (max 0 (2 - s / r))

def score (L : WordLen H) (r : ℝ) (P : H →₀ ℝ) (y : H) : ℝ :=
  P.sum fun h c => c * tent r (L.len (h⁻¹ * y))

def qmax (L : WordLen H) (r : ℝ) (P : H →₀ ℝ) : ℝ := ⨆ y, score L r P y

def phi (L : WordLen H) (r : ℝ) (P : H →₀ ℝ) : ℝ := max 0 (qmax L r P - 0.8)

def IsProb (P : H →₀ ℝ) : Prop := (∀ h, 0 ≤ P h) ∧ P.sum (fun _ c => c) = 1

def jump (h h' : H) : H →₀ ℝ := Finsupp.single h 1 - Finsupp.single h' 1

def tr (g : H) (P : H →₀ ℝ) : H →₀ ℝ := P.mapDomain (g * ·)

def dirD {Λ : Type*} (Y : (H →₀ ℝ) → Λ → ℝ) : List (H →₀ ℝ) → (H →₀ ℝ) → Λ → ℝ
  | [], P, o => Y P o
  | J :: Js, P, o => deriv (fun t : ℝ => dirD Y Js (P + t • J) o) 0

universe uLab uGroup

structure SmoothField (H : Type uGroup) [Group H] where
  Lab : Type uLab
  [act : MulAction H Lab]
  Y : (H →₀ ℝ) → Lab → ℝ
  equivar : ∀ g P o, Y (tr g P) (g • o) = Y P o
  finite_supp : ∀ S : Finset H, ∃ T : Finset Lab, ∀ P : H →₀ ℝ, P.support ⊆ S → ∀ o, o ∉ T → Y P o = 0
  smooth : ∀ (S : Finset H) (o : Lab),
    ContDiff ℝ ∞ fun x : S → ℝ => Y (∑ h : S, Finsupp.single h.1 (x h)) o
  nonneg : ∀ P, IsProb P → ∀ o, 0 ≤ Y P o

attribute [instance] SmoothField.act

def pair {Λ : Type*} (K : Λ → Λ → ℝ) (U V : Λ → ℝ) : ℝ := ∑ᶠ ξ, ∑ᶠ η, K ξ η * U ξ * V η

def Pattern {α β : Type*} (f : α → β) := (Set.range f).Finite

def Covered {α β ι : Type*} (f : α → β → ι → ℝ) : Prop :=
  ∃ s : Finset (α → ι), ∀ x t i, f x t i ≠ 0 → ∃ g ∈ s, g x = i

section
variable {α β ι : Type*}
structure Probes (L : WordLen H) (P : α → β → H →₀ ℝ) : Prop where
  values : ∀ r : ℕ, 0 < r → ∀ y : α → H, Pattern fun x t => score L r (P x t) (y x)
  cover : ∀ r : ℕ, 0 < r → Covered fun x t y => score L r (P x t) y

def PatternField (L : WordLen H) (Y : (H →₀ ℝ) → ι → ℝ) : Prop :=
  ∀ {α β : Type} {P : α → β → H →₀ ℝ}, Probes L P →
    Covered (fun x t => Y (P x t)) ∧ ∀ i : α → ι, Pattern fun x t => Y (P x t) (i x)

end

structure SpatialChannel (L : WordLen H) (r r' ε a B : ℝ) extends SmoothField.{0, _} H where
  K : Lab → Lab → ℝ
  patterns : PatternField L Y
  K_patterns : Pattern (fun p : Lab × Lab => K p.1 p.2)
  K_symm : ∀ ξ η, K ξ η = K η ξ
  K_abs : ∀ ξ η, |K ξ η| ≤ 1
  K_inv : ∀ (g : H) ξ η, K (g • ξ) (g • η) = K ξ η
  mass : ∀ P, IsProb P → ∑ᶠ o, Y P o ≤ 2
  gain : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (S : Finset H) (P : ℝ → H →₀ ℝ),
    (∀ u, (P u).support ⊆ S) → (∀ u, IsProb (P u)) → (∀ h, Measurable fun u => P u h) →
    ∀ Pm : H →₀ ℝ, (∀ h, Pm h = ∫ u, P u h ∂μ) →
    (∫ u, pair K (Y (P u)) (Y (P u)) ∂μ) -
        pair K (fun o => ∫ u, Y (P u) o ∂μ) (fun o => ∫ u, Y (P u) o ∂μ) ≥
      (∫ u, phi L r (P u) ∂μ) - phi L r' Pm - 30 * ε
  deriv_zero : ∀ P, IsProb P → ∀ h h' o, Y P o = 0 → dirD Y [jump h h'] P o = 0
  fisher : ∀ P, IsProb P → ∀ h h',
    ∑ᶠ o, (dirD Y [jump h h'] P o) ^ 2 / Y P o ≤ (a * (1 + L.len (h⁻¹ * h'))) ^ 2
  deriv_bound : ∀ P, IsProb P → ∀ js : List (H × H), js.length ≤ 3 →
    ∑ᶠ o, |dirD Y (js.map fun j => jump j.1 j.2) P o| ≤ B

structure CentreField (L : WordLen H) (r : ℝ) (N : ℕ) (B : ℝ) where
  Y : (H →₀ ℝ) → H → ℝ
  equivar : ∀ g P y, Y (tr g P) (g * y) = Y P y
  patterns : PatternField L Y
  supp : ∀ P y, Y P y ≠ 0 → 0.58 < score L r P y
  smooth : ∀ (S : Finset H) (y : H),
    ContDiff ℝ ∞ fun x : S → ℝ => Y (∑ h : S, Finsupp.single h.1 (x h)) y
  nonneg : ∀ P, IsProb P → ∀ y, 0 ≤ Y P y
  prob : ∀ P, IsProb P → 0.70 < qmax L r P → ∑ᶠ y, Y P y = 1
  mass : ∀ P, IsProb P → ∑ᶠ y, Y P y ≤ 1
  card : ∀ P, IsProb P → {y | 0.58 < score L r P y}.Finite ∧ {y | 0.58 < score L r P y}.ncard ≤ N
  deriv_bound : ∀ P, IsProb P → ∀ js : List (H × H), js.length ≤ 4 →
    ∑ᶠ y, |dirD Y (js.map fun j => jump j.1 j.2) P y| ≤ B

end Bost.An
