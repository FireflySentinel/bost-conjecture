module

public import Bost.KK.Descent.Factorization.EndpointIntertwine

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar _root_.Bost.KK.Group TripleModule

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "Q" => (1-evenProjection c)
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance endpointLocalEquivCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance endpointLocalEquivRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _

set_option backward.isDefEq.respectTransparency false

local notation "e" => comparisonDiagCycle c hc 1

def endpointLocalEquiv (T : (e).E.hilbert.adjointable)
    (ho : (e).grading*T= -(T*(e).grading))
    (hl : ∀ a : X.alg.carrier, (e).representation a*T.val ∈ (e).E.hilbert.compactOperators)
    (hr : ∀ a : X.alg.carrier, T.val*(e).representation a ∈ (e).E.hilbert.compactOperators)
    (hOp : ∀ x : (W).V, (localPerturbationCycle (e) T ho hl hr).operator.val x =
      (matrix (M) (comparisonOperator 0 (c.operator*Q))).val x) :
    CycleEquiv (endpointCycle c).toKasparovCycle
      (localPerturbationCycle (e) T ho hl hr).toKasparovCycle where
  map := endpointEquivCLM c
  right x b := ((W).isAdjoint_star (endpointUnitary c)).rightLinear x b
  inner := endpointEquiv_inner c
  action := endpoint_intertwine_action c
  grading := endpoint_intertwine_grade c
  representation := endpoint_intertwine_rep c hc
  operator x := (endpoint_intertwine_op c hc x).trans (hOp (endpointEquivCLM c x)).symm

end Bost.KK.Factorization
