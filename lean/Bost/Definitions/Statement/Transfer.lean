module

public import Definitions.Statement.KTheory
public import Definitions.LocallyCompact.HaarCrossedProduct
public import Definitions.Analytic.Unitization
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure WithLp

namespace Bost.Statement

section Measures

variable {G X : Type*} [Group G] [MulAction G X]

def IsProbability (m : X →₀ ℝ) : Prop :=
  (∀ x, 0 ≤ m x) ∧ (m.sum fun _ c => c) = 1

def distL1 (m m' : X →₀ ℝ) : ℝ :=
  (m - m').sum fun _ c => |c|

def translate (g : G) (m : X →₀ ℝ) : X →₀ ℝ :=
  Finsupp.mapDomain (fun x => g • x) m

end Measures

section Matrices

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  {α : IsometricAction ℂ G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ]
  [SFinite μ] {ι : Type*} [Fintype ι]

abbrev TransferAlgebra (α : IsometricAction ℂ G A) (μ : Measure G) [α.StronglyContinuous]
    [IsMulLeftInvariant μ] [SFinite μ] :=
  Analytic.BanachUnitization ℂ (LocallyCompact.HaarCrossedProduct α μ)

def matrixNorm (v : Matrix ι ι (TransferAlgebra α μ)) : ℝ :=
  ⨆ i, ∑ j, ‖v i j‖

def defect [DecidableEq ι] (v : Matrix ι ι (TransferAlgebra α μ)) : ℝ :=
  matrixNorm (v * v - v)

variable {X : Type*} [MulAction G X]

def Propagates (z : ι → X →₀ ℝ) (r : ℝ) (v : Matrix ι ι (TransferAlgebra α μ)) : Prop :=
  ∀ i j, ((ofLp (v i j)).fst ≠ 0 → distL1 (z i) (z j) ≤ r) ∧
    ∀ᵐ g ∂μ, (ofLp (v i j)).snd g ≠ 0 → distL1 (z i) (translate g (z j)) ≤ r

def propagation (z : ι → X →₀ ℝ) (v : Matrix ι ι (TransferAlgebra α μ)) : ℝ :=
  sInf {r | 0 ≤ r ∧ Propagates z r v}

def binomialCoefficient (k : ℕ) : ℂ :=
  ∏ i ∈ Finset.range k, ((-1 / 2 : ℂ) - i) / (i + 1)

def idempotentCorrection [DecidableEq ι] (v : Matrix ι ι (TransferAlgebra α μ)) :
    Matrix ι ι (TransferAlgebra α μ) :=
  (1 / 2 : ℂ) • (1 : Matrix ι ι (TransferAlgebra α μ)) +
    (v - (1 / 2 : ℂ) • (1 : Matrix ι ι (TransferAlgebra α μ))) *
    ∑' k, binomialCoefficient k • ((4 : ℂ) • (v * v - v)) ^ k

end Matrices

section Graph

variable {G X : Type*} [Group G] [MulAction G X]

def graphLength (Γ : SimpleGraph X) (o : X) (g : G) : ℝ :=
  Γ.dist o (g • o)

end Graph

end Bost.Statement
