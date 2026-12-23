module

public import Definitions.Analytic.KasparovCycle
public import Definitions.LocallyCompact.StronglyContinuous

@[expose] public section

noncomputable section

open Filter

open scoped Topology

namespace Bost.Analytic

variable {G : Type*} [TopologicalSpace G]

variable {𝕜 A B : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

namespace EquivariantHilbertModule

variable (E : EquivariantHilbertModule β)

class StronglyContinuous : Prop where
  continuous_orbit (x : E.hilbert.V) : Continuous fun g : G => E.act g x

end EquivariantHilbertModule

structure ContinuousKasparovCycle (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B)
    extends KasparovCycle α β where
  continuous_domain : α.StronglyContinuous
  continuous_codomain : β.StronglyContinuous
  continuous_module : E.StronglyContinuous
  continuous_equivariance_defect (a : A) :
    Continuous fun g : G => (E.translateMap g operator.val - operator.val) * representation a

end Bost.Analytic
