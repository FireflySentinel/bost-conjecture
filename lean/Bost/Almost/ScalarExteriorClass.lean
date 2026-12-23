module

public import Bost.Almost.GradedGammaCompare

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External Bost.KK.External.TensorModel
open OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.Almost

universe v w

variable {G : Type v} [Group G] [TopologicalSpace G]
    {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]

local notation "α" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local instance : (α).PreservesStar := ⟨fun _ _ => rfl⟩
local notation "β" => minimalAction (α) ν
theorem scalarExteriorClass
    (c : ContinuousKasparovCycle.{_,0,0,0,0} (IsometricAction.trivial : IsometricAction ℂ G ℂ)
      (IsometricAction.trivial : IsometricAction ℂ G ℂ)) :
    Quotient.mk (continuousKasparovHomotopySetoid ν ν) (shrinkCycle.{0} (scalarExteriorTransport ν (c.exterior ν))) =
      Quotient.mk _ (c.tensor ν) :=
  scalarExteriorClass_of_embedding ν c (Linking.operatorEmbedding (N := N) c.E.hilbert)
    (Linking.equivariantEmbedding (N := N) c.E)

end Bost.Almost
