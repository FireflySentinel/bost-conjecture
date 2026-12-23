module

public import Bost.KK.External.GeneralCycle
public import Bost.KK.External.TensorClassPullback

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] {A A' B N : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  [SeparableSpace A] [SeparableSpace A'] [SeparableSpace B] [SeparableSpace N]
  {α : IsometricAction ℂ G A} [α.PreservesStar] [α.StronglyContinuous]
  {α' : IsometricAction ℂ G A'} [α'.PreservesStar] [α'.StronglyContinuous]
  {β : IsometricAction ℂ G B} [β.PreservesStar]
  (c : ContinuousKasparovCycle.{v,0,u,u,u} α β) (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  (f : A' →⋆ₙₐ[ℂ] A) (hf : ∀ g a, f (α' g a) = α g (f a))

abbrev tensorPullbackClass := TensorModel.tensorPullbackClass c (Linking.operatorEmbedding (N := N) c.E.hilbert) ν
  (Linking.equivariantEmbedding (N := N) c.E) f hf

end Bost.KK.External
