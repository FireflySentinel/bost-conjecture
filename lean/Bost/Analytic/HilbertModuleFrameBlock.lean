module

public import Bost.Analytic.HilbertModuleComplete

@[expose] public noncomputable section

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] (M : HilbertModule 𝕜 B)

def frameBlock (x y : ℕ → M.V) (n : ℕ) : M.adjointable :=
  ∑ i ∈ Finset.range n, (M.adjointableRankOne (x i) (x i)+M.adjointableRankOne (y i) (y i))

end Bost.Analytic.HilbertModule
