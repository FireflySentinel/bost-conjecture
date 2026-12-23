module

public import Definitions.BottInst
public import Definitions.Statement.Transfer
public import Definitions.Statement.Subgroup
public import Definitions.Analytic.CrossedInvolution

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure WithLp Filter Topology

namespace Bost.Statement

universe u v w

def TransferTheorem : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {X : Type v} [MulAction G X] [MulAction.IsPretransitive G X] (Γ : SimpleGraph X),
    (∀ x : X, IsOpen (MulAction.stabilizer G x : Set G)) →
    Γ.Connected → (∀ x, (Γ.neighborSet x).Finite) →
    (∀ (g : G) (x y : X), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y) →
    ∀ (o : X) {A : Type w} [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] [α.StronglyContinuous]
    {m : ℕ} (p : Matrix (Fin m) (Fin m) (TransferAlgebra α μ)) (hp : p * p = p),
    (∃ a : ℝ, 0 < a ∧ ∀ i j,
      Integrable (fun g => Real.exp (a * graphLength Γ o g) * ‖(ofLp (p i j)).snd g‖) μ) →
    ∃ (N : ℕ → ℕ) (a : ∀ n, Matrix (Fin (N n)) (Fin (N n)) (TransferAlgebra α μ))
      (z : ∀ n, Fin (N n) → X →₀ ℝ),
      (∀ n i, IsProbability (z n i)) ∧ (∃ K : ℕ, ∀ n i, (z n i).support.card ≤ K) ∧
      Tendsto (fun n => propagation (z n) (a n)) atTop (𝓝 0) ∧
      (∃ C : ℝ, ∀ᶠ n in atTop, matrixNorm (a n) ≤ Real.exp (C * n)) ∧
      (∀ c : ℝ, 0 < c → Tendsto (fun n => defect (a n) * Real.exp (c * n)) atTop (𝓝 0)) ∧
      ∀ᶠ n in atTop, ∃ h : idempotentCorrection (a n) * idempotentCorrection (a n) =
          idempotentCorrection (a n), ∃ r : ℕ,
        idempotentClass ℂ (idempotentCorrection (a n)) h = idempotentClass ℂ p hp +
          idempotentClass ℂ (1 : Matrix (Fin r) (Fin r) (TransferAlgebra α μ)) (mul_one 1)

def OpenTheorem : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {A : Type w} [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] [α.StronglyContinuous],
    (∀ H : OpenSubgroup G, CompactSpace (H ⧸ Subgroup.connectedComponentOfOne H) →
      ∀ j : ℤ, Subsingleton (Analytic.NonUnitalK ℂ
        (I := LocallyCompact.HaarCrossedProduct (subgroupAction α H) (subgroupMeasure μ H)) j)) →
    ∀ j : ℤ, Subsingleton (Analytic.NonUnitalK ℂ (I := LocallyCompact.HaarCrossedProduct α μ) j)

end Bost.Statement
