module

public import Definitions.Analytic.HilbertModuleCompact

@[expose] public section

noncomputable section

open scoped Topology

open Filter ContinuousLinearMap

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace 𝕜 B] [StarModule 𝕜 B] (M : HilbertModule 𝕜 B)

def innerCLM (x : M.V) : M.V →L[𝕜] B :=
  (M.innerLinear x).mkContinuous ‖x‖ (M.inner_bound x)

end Bost.Analytic.HilbertModule
