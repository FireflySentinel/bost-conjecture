module

public import Definitions.Analytic.Unitization

@[expose] public section

noncomputable section

open WithLp

namespace Bost.Analytic

variable {𝕜 : Type*} [NormedField 𝕜] {E R : Type*}
    [NonUnitalNormedRing E] [NonUnitalNormedRing R]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 R]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]
    (f : E →ₙₐ[𝕜] R)

def unitizedComparison : BanachUnitization 𝕜 E →ₐ[𝕜] BanachUnitization 𝕜 R :=
  (Unitization.lift ((includeIdeal 𝕜 (I := R)).comp f)).comp
    (unitizationAlgEquiv 𝕜).toAlgHom

end Bost.Analytic
