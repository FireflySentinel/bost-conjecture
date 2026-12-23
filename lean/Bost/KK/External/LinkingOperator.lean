module

public import Bost.KK.External.LinkingModule
public import Bost.KK.External.TensorOperator

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness ContinuousLinearMap TopologicalSpace Filter

namespace Bost.KK.External.Linking

universe u

variable {B N : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  (M : HilbertModule.{0,u,u} ℂ B)


def operatorEmbedding : TensorModel.OperatorEmbedding (embedding (N := N) M) where
  corner := firstCorner M
  corner_vec := firstCorner_embedE M

end Bost.KK.External.Linking
