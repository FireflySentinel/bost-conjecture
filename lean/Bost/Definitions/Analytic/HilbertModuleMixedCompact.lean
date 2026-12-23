module

public import Definitions.Analytic.HilbertModuleComplete

@[expose] public section

noncomputable section

open ContinuousLinearMap

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
    (M N : HilbertModule 𝕜 B)

def mixedRankOne (x : N.V) (y : M.V) : M.V →L[𝕜] N.V := (N.right.flip x).comp (M.innerCLM y)

def mixedCompactOperators : Submodule 𝕜 (M.V →L[𝕜] N.V) :=
  (Submodule.span 𝕜 (Set.range fun p : N.V × M.V => M.mixedRankOne N p.1 p.2)).topologicalClosure

variable [StarModule 𝕜 B]

end Bost.Analytic.HilbertModule
