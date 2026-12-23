module

public import Bost.KK.Unit
public import Bost.KK.Category

@[expose] public noncomputable section

open TopologicalSpace

namespace Bost.KK.Factorization

open Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {A B Z : Obj.{u} 𝕜 G}

def kernelPullbackCycle (d : A.Cycle B) (f : EquivHom Z A) : Z.Cycle B :=
  @ContinuousKasparovCycle.homPullback 𝕜 G A.alg.carrier B.alg.carrier _ _
    A.alg.normedRing A.alg.starRing A.alg.normedSpace B.alg.normedRing B.alg.starRing
    B.alg.cstarRing B.alg.normedSpace B.alg.starModule A.alg.action B.alg.action _
    Z.alg.carrier Z.alg.normedRing Z.alg.starRing Z.alg.normedSpace Z.alg.action Z.continuous
    d f.toHom f.norm_le f.equivariant

end Bost.KK.Factorization
