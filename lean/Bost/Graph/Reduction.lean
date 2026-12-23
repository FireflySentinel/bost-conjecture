module

public import Bost.Statement.Theorems
public import Bost.Analytic.ComponentQuotient
public import Bost.Graph.Support

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Topology WithLp

namespace Bost.Graph

universe u w

def TrivialK (D : Type*) [NonUnitalNormedRing D] [NormedSpace ℂ D]
    [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] (j : ℤ) : Prop :=
  Subsingleton (Analytic.NonUnitalK ℂ (I := D) j)

theorem TrivialK.subsingletonK {D : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D]
    [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] {j : ℤ} (h : TrivialK D j) :
    Subsingleton (Analytic.NonUnitalK ℂ (I := D) j) :=
  h

def AlmostConnectedVanishing {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] {A : Type w} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] : Prop :=
  ∀ H : OpenSubgroup G, CompactSpace (H ⧸ Subgroup.connectedComponentOfOne H) →
    ∀ j : ℤ, TrivialK (LocallyCompact.HaarCrossedProduct (Statement.subgroupAction α H)
      (Statement.subgroupMeasure μ H)) j

def ComponentCompactlyGenerated (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop :=
  ∃ K : Set (Analytic.ComponentQuotient G), IsCompact K ∧ Subgroup.closure K = ⊤

def IdempotentReduction : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {A : Type w} [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] [α.StronglyContinuous],
    ComponentCompactlyGenerated G → AlmostConnectedVanishing μ α →
    ∀ {m : ℕ} (p : Matrix (Fin m) (Fin m) (Statement.TransferAlgebra α μ)) (hp : p * p = p),
      ∃ y : TopK.K ℂ ℂ 0, TopK.map (Analytic.scalarSection ℂ) 0 y = Statement.idempotentClass ℂ p hp

def CompactlyGeneratedOpen : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {A : Type w} [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] [α.StronglyContinuous],
    ComponentCompactlyGenerated G → AlmostConnectedVanishing μ α →
    ∀ j : ℤ, TrivialK (LocallyCompact.HaarCrossedProduct α μ) j

def CosetSetup : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G],
    ComponentCompactlyGenerated G →
    ∃ (X : Type u) (_ : MulAction G X) (_ : MulAction.IsPretransitive G X) (Γ : SimpleGraph X)
      (hX : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G)),
      Γ.Connected ∧ (∀ x, (Γ.neighborSet x).Finite) ∧
      (∀ (g : G) (x y : X), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y) ∧
      ∀ S : Finset (EFin X), S.Nonempty →
        CompactSpace (labelStabilizer hX S ⧸ Subgroup.connectedComponentOfOne (labelStabilizer hX S))

def Truncation : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {X : Type u} [MulAction G X] [MulAction.IsPretransitive G X] (Γ : SimpleGraph X),
    (∀ x : X, IsOpen (MulAction.stabilizer G x : Set G)) →
    Γ.Connected → (∀ x, (Γ.neighborSet x).Finite) →
    (∀ (g : G) (x y : X), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y) →
    ∀ (o : X) {A : Type w} [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] [α.StronglyContinuous]
    {m : ℕ} (p : Matrix (Fin m) (Fin m) (Statement.TransferAlgebra α μ)) (hp : p * p = p),
    ∃ (p' : Matrix (Fin m) (Fin m) (Statement.TransferAlgebra α μ)) (hp' : p' * p' = p'),
      (∃ a : ℝ, 0 < a ∧ ∀ i j,
        Integrable (fun g => Real.exp (a * Statement.graphLength Γ o g) * ‖(ofLp (p' i j)).snd g‖) μ) ∧
      Statement.idempotentClass ℂ p' hp' = Statement.idempotentClass ℂ p hp

def CellsVanishing : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {X : Type u} [MulAction G X]
    (hX : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G))
    {A : Type w} [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.StronglyContinuous],
    (∀ S : Finset (EFin X), S.Nonempty → ∀ j : ℤ, Subsingleton (Analytic.NonUnitalK ℂ
      (I := LocallyCompact.HaarCrossedProduct (Statement.subgroupAction α (labelStabilizer hX S))
        (Statement.subgroupMeasure μ (labelStabilizer hX S))) j)) →
    ∀ {Q ι : Type} [Fintype Q] [Fintype ι] [DecidableEq ι] {n : ℕ} (z : ι → EFin X)
      (τ : Fin n → Q) (θ : ℝ) (j : ℤ),
      Subsingleton (Analytic.NonUnitalK ℂ (I := SupportIdeal α μ z τ θ) j)

end Bost.Graph
