module

public import Bost.KK.External.LinkingAction
public import Bost.KK.External.LinkingOperator
public import Bost.KK.External.ExteriorCycle

@[expose] public section

noncomputable section
open Bost.KK.External Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B N : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  [SeparableSpace B] [SeparableSpace N] {α : IsometricAction ℂ G A} [α.PreservesStar]
  {β : IsometricAction ℂ G B} [β.PreservesStar]
  (c : ContinuousKasparovCycle.{v,0,u,u,u} α β)

variable (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]

abbrev exterior := TensorModel.exterior c (Linking.operatorEmbedding (N := N) c.E.hilbert) ν (Linking.equivariantEmbedding (N := N) c.E)

end Bost.Analytic.ContinuousKasparovCycle
