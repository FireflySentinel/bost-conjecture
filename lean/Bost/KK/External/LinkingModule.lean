module

public import Bost.KK.External.TensorModel
public import Bost.KK.External.TensorMultiplier

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External.Linking

universe u

variable {B N : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  (M : HilbertModule.{0,u,u} ℂ B)


def embedding : TensorModel.ModuleEmbedding (N := N) (L₀ := Alg M) M where
  vec := embedE M
  coeff := embedB M
  vec_right := embedE_right M
  vec_inner := embedE_inner M
  norm_tensorCoeff := norm_embedCoeff M

end Bost.KK.External.Linking
