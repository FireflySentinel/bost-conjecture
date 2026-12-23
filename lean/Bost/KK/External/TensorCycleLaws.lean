module

public import Bost.KK.External.GeneralCycle
public import Bost.KK.External.TensorCycleModel

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace

namespace Bost.KK.External

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B N : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
    [SeparableSpace A] [SeparableSpace B] [SeparableSpace N]
    {α : IsometricAction ℂ G A} [α.PreservesStar] [α.StronglyContinuous]
    {β : IsometricAction ℂ G B} [β.PreservesStar]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
    (c : ContinuousKasparovCycle.{v,0,u,u,u} α β)

local notation "o" => Linking.operatorEmbedding (N := N) c.E.hilbert
local notation "a" => Linking.equivariantEmbedding (N := N) c.E

abbrev tensorCycle_star_operator := TensorModel.tensorCycle_star_operator c (o) ν (a)

end Bost.KK.External
