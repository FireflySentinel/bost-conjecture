module

public import Definitions.LocallyCompact.KasparovHomotopyClasses

public import Bost.LocallyCompact.KasparovGroupRestriction

@[expose] public section

noncomputable section
open TopologicalSpace

namespace Bost.Analytic

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B)

end Bost.Analytic
