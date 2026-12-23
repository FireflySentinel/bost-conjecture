module

public import Definitions.Statement.Theorems

public import Bost.Statement.Transfer
public import Bost.Statement.Subgroup
public import Bost.Analytic.CrossedInvolution

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure WithLp Filter Topology

namespace Bost.Statement

universe u v w

def finiteOrderRing (G : Type*) [Group G] : Subring ℚ :=
  Subring.closure {q | ∃ H : Subgroup G, Finite H ∧ q = ((Nat.card H : ℚ))⁻¹}

def TraceTheorem : Prop :=
  ∀ (G : Type u) [Group G] (n : ℕ) (e : Matrix (Fin n) (Fin n) (Ell1 G ℂ)), e * e = e →
    ∃ q ∈ finiteOrderRing G, (q : ℂ) = ∑ i, e i i 1

def IdempotentTheorem : Prop :=
  ∀ (G : Type u) [Group G], (∀ g : G, IsOfFinOrder g → g = 1) →
    (∀ (n : ℕ) (e : Matrix (Fin n) (Fin n) (Ell1 G ℂ)), e * e = e →
      ∃ k : ℤ, (k : ℂ) = ∑ i, e i i 1) ∧
    ∀ e : Ell1 G ℂ, e * e = e → e = 0 ∨ e = 1

end Bost.Statement
