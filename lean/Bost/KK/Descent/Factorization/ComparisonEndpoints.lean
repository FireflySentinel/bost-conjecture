module

public import Bost.KK.Descent.Factorization.ComparisonZeroDegenerate
public import Bost.KK.Descent.Factorization.CycleAlgebraDiagonal
public import Bost.KK.Descent.Factorization.ComparisonPerturbation
public import Bost.KK.Unit
public import Bost.Criterion.Universal.Morita

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar KK.Group
open TripleModule

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "Q" => (1-evenProjection c)
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance comparisonEndpointsFinalCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

theorem comparisonZero_class : ofHom (cycleDiag c hc 0) ≫ cls (comparisonCycle c hc)=0 := by
  rw [left_hom_class (cycleDiag c hc 0) (comparisonCycle c hc) (show Uniqueness.IsSA (comparisonCycle c hc) from comparisonOp_star c)]
  change cls (comparisonDiagCycle c hc 0)=0
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨degenerateHomotopy _ (comparisonZero_degenerate c hc)⟩)

end Bost.KK.Factorization
