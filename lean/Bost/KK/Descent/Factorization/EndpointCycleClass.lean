module

public import Bost.KK.Descent.Factorization.EndpointZeroCycle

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

local instance endpointCycleClassCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance endpointCycleClassRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _

set_option backward.isDefEq.respectTransparency false

def endpointCycle : X.Cycle Y := sumCycleC c.opposite (sumCycleC (zeroGradCycle c) (zeroOpCycle c X).opposite)

theorem endpointCycle_class : cls (endpointCycle c) = -cls c := by
  rw [endpointCycle,← cls_add_cls,← cls_add_cls,zeroGradCycle_class,
    show cls (zeroOpCycle c X).opposite = -cls (zeroOpCycle c X) from rfl,
    zeroOpCycle_class,neg_zero,add_zero,add_zero]
  rfl

end Bost.KK.Factorization
