module

public import Bost.Lafforgue.Poincare.EquivariantContinuity
public import Bost.Lafforgue.Poincare.EquivariantWeightTwist
public import Bost.Lafforgue.Poincare.EquivariantGraphDefect

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

def EquivariantApproxAt (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : Submodule ℂ ((ℂ × C.wLp s p) × (ℂ × C.wLp s p)))
    (T : ℂ × C.Amb → ℂ × C.Amb) (g : Q) (ε : ℝ) {N : ℕ}
    (a b : Fin N → ℂ × (V → Lam V)) : Prop :=
  (∀ x : ℂ × C.wLp s p, ∃ y : ℂ × C.wLp s p,
    C.hatEmbed s p y = C.conjOp T g (C.hatEmbed s p x) - T (C.hatEmbed s p x) - C.finRankOp a b (C.hatEmbed s p x) ∧
    ‖y‖ ≤ ε * ‖x‖) ∧
  (∀ x ∈ D, ∃ y ∈ D, ∃ v : ℂ × C.wLp s p,
    C.hatEmbed s p y.1 = C.conjOp T g (C.hatEmbed s p x.1) - T (C.hatEmbed s p x.1) - C.finRankOp a b (C.hatEmbed s p x.1) ∧
    C.hatEmbed s p v = C.conjOp T g (C.hatEmbed s p x.2) - T (C.hatEmbed s p x.2) - C.finRankOp a b (C.hatEmbed s p x.2) ∧
    ‖y.2 + v‖ ≤ ε * ‖x.1‖)

theorem equivariantApproxAt_of_operators {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {D : Submodule ℂ ((ℂ × C.wLp s p) × (ℂ × C.wLp s p))}
    {T : ℂ × C.Amb → ℂ × C.Amb} {g : Q} {ε : ℝ} {N : ℕ} {a b : Fin N → ℂ × (V → Lam V)}
    (S B : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p)) (hD : AnticommutatorOn D S B)
    (hS : ‖S‖ ≤ ε) (hB : ‖B‖ ≤ ε) (h : ∀ x : ℂ × C.wLp s p,
      C.hatEmbed s p (S x) = C.conjOp T g (C.hatEmbed s p x) - T (C.hatEmbed s p x) - C.finRankOp a b (C.hatEmbed s p x)) :
    C.EquivariantApproxAt s p D T g ε a b := by
  constructor
  · intro x
    exact ⟨S x,h x,(S.le_opNorm x).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))⟩
  · intro x hx
    refine ⟨(S x.1,B x.1-S x.2),hD x hx,S x.2,h x.1,h x.2,?_⟩
    rw [sub_add_cancel]
    exact (B.le_opNorm x.1).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

end Chart

end Bost.Lafforgue
