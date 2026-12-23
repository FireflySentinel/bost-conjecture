module

public import Bost.Graph.Bott.Defs
public import Bost.LocallyCompact.HaarPositionDistance

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Matrix MeasureTheory MeasureTheory.Measure WithLp

namespace Bost.Graph.Bott

open Bost.TopK Bost.Spec

universe u v w

def TowerContinuous : Prop :=
  ∀ {R : Type v} [NormedRing R] [NormedAlgebra ℂ R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) {Z : Type} [TopologicalSpace Z] (a : Z → Matrix ι ι R) (sh : Z → ℕ → ι → ℝ),
    Continuous a → (∀ k i, Continuous fun z => sh z k i) → ∀ k : ℕ,
    Continuous fun p : Z × (axis ℂ 0 k → I) => tower ρ (a p.1) (sh p.1) k p.2

def TowerMap : Prop :=
  ∀ {R : Type v} [NormedRing R] [NormedAlgebra ℂ R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : R →+* R), (∀ c : ℂ, φ (algebraMap ℂ R c) = algebraMap ℂ R c) →
    ∀ (ρ : ℝ) (a : Matrix ι ι R) (sh : ℕ → ι → ℝ) (k : ℕ) (x : axis ℂ 0 k → I),
      (tower ρ a sh k x).map φ = tower ρ (a.map φ) sh k x

def TowerExact : Prop :=
  ∀ {R : Type v} [NormedRing R] [NormedAlgebra ℂ R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (e : Idempotent R ι) (sh : ℕ → ι → ℝ), (∀ k i, sh k i = 0) →
    ∀ (k : ℕ) (x : axis ℂ 0 k → I), tower ρ e.val sh k x = (iterC ρ e k x).val

def TowerBoundary : Prop :=
  ∀ {R : Type v} [NormedRing R] [NormedAlgebra ℂ R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (a : Matrix ι ι R) (sh : ℕ → ι → ℝ), (∀ k i, 0 ≤ sh k i ∧ sh k i + 3 / 2 ≤ 2 * ρ) →
    ∀ (k : ℕ) (x : axis ℂ 0 k → I), x ∈ Cube.boundary (axis ℂ 0 k) →
      IsScalarMatrix (tower ρ a sh k x)

def TowerIsolated : Prop :=
  ∀ {R : Type v} [NormedRing R] [NormedAlgebra ℂ R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (a : Matrix ι ι R) (sh : ℕ → ι → ℝ) (k : ℕ) (x : axis ℂ 0 k → I) (i : ι),
    (∃ j : Fin k, Psi (tParam ρ k x j - sh j i) = 0) → IsoScalar (orig k) i (tower ρ a sh k x)

def TowerDefect : Prop :=
  ∀ m : ℕ, ∃ C : ℕ, ∀ {R : Type v} [NormedRing R] [NormedAlgebra ℂ R] [NormOneClass R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (a : Matrix ι ι R) (sh : ℕ → ι → ℝ)
    (x : axis ℂ 0 m → I), TowerLocal ρ a sh m x →
      ‖tower ρ a sh m x‖ ≤ C * (1 + ‖a‖) ^ C ∧
      ‖tower ρ a sh m x - tower ρ a sh m x * tower ρ a sh m x‖ ≤ C * (1 + ‖a‖) ^ C * ‖a - a * a‖

def ClassIter : Prop :=
  ∀ {R : Type v} [NormedRing R] [NormedAlgebra ℂ R] {N : ℕ} (ρ : ℝ), 1 ≤ ρ →
    ∀ (e f : Idempotent R (Fin N)) (b : ℕ)
      (h : ∀ x ∈ Cube.boundary (axis ℂ 0 (b + 1)), iterC ρ e (b + 1) x = iterC ρ f (b + 1) x),
      classAt (𝕜 := ℂ) (j := 0) b (pairDifferenceCube (iterC ρ e (b + 1)) (iterC ρ f (b + 1)) h) =
        Statement.idempotentClass ℂ e.val e.property - Statement.idempotentClass ℂ f.val f.property

def TowerPropagates : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {A : Type w} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous]
    {Y : Type u} [PseudoMetricSpace Y] [MulAction G Y] [IsIsometricSMul G Y]
    {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → Y) (r : ℝ), 0 ≤ r →
    ∀ a : Matrix ι ι (Statement.TransferAlgebra α μ),
      LocallyCompact.HaarCrossedProduct.Propagates z r a →
      ∀ (ρ : ℝ) (sh : ℕ → ι → ℝ) (k : ℕ) (x : axis ℂ 0 k → I),
        LocallyCompact.HaarCrossedProduct.Propagates (fun κ => z (orig k κ)) (6 ^ k * r)
          (tower ρ a sh k x)

def EntryWitness : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {A : Type w} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous]
    {Y : Type u} [PseudoMetricSpace Y] [MulAction G Y] [IsIsometricSMul G Y]
    (y y' : Y) (r : ℝ) (b : Statement.TransferAlgebra α μ),
    LocallyCompact.HaarCrossedProduct.EntryPropagation y y' r b → b ≠ 0 →
      ∃ g : G, dist y (g • y') ≤ r

def AllowedIdemFix : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {A : Type w} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous]
    {X : Type u} [MulAction G X] {κ : Type} [Fintype κ] [DecidableEq κ] {Q : Type} {n : ℕ}
    (pos : κ → EFin X) (τ : Fin n → Q) (θ : ℝ) (x : Q → I)
    (M : Matrix κ κ (Statement.TransferAlgebra α μ)),
    Allowed α μ pos τ θ x M → 4 * ‖M - M * M‖ < 1 → Allowed α μ pos τ θ x (idemFix M)

def PropagationInput : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {A : Type w} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous]
    {X : Type u} [MulAction G X] {N : ℕ} (z : Fin N → X →₀ ℝ)
    (a : Matrix (Fin N) (Fin N) (Statement.TransferAlgebra α μ)) (δ : ℝ),
    (∀ i, Statement.IsProbability (z i)) → Statement.propagation z a < δ →
    ∃ (w : Fin N → EFin X) (r : ℝ), 0 ≤ r ∧ r < δ ∧ (∀ i x, (w i).val x = z i x) ∧
      LocallyCompact.HaarCrossedProduct.Propagates
        (fun i => (show LocallyCompact.ProbabilityPosition X from w i)) r a

end Bost.Graph.Bott
