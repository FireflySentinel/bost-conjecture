module

public import Bost.LocallyCompact.BanachPairOperatorAlgebra
public import Bost.Analytic.FredholmClutchProjection
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

noncomputable section
open Matrix

namespace Bost.Analytic.BanachPair


variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    (E : BanachPair 𝕜 B)

instance pairedOperatorAlgebraScalar : Algebra 𝕜 E.moduleOperatorAlgebra :=
  Subalgebra.algebra E.moduleOperatorAlgebra

instance pairedOperatorAlgebraModule : Module 𝕜 E.moduleOperatorAlgebra :=
  Submodule.module E.moduleOperatorAlgebra.toSubmodule

abbrev compactOperatorAlgebra : NonUnitalSubalgebra 𝕜 E.moduleOperatorAlgebra :=
  idealAlgebra E.compactOperatorIdeal.asIdeal

def fredholmProjection (T S : E.moduleOperatorAlgebra)
    (hT : T * S - 1 ∈ E.compactOperatorIdeal.asIdeal) (hS : S * T - 1 ∈ E.compactOperatorIdeal.asIdeal) :
    NormalizedIdealProjection E.compactOperatorIdeal.asIdeal (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) 𝕜) :=
  idealFredholmProjection (𝕜 := 𝕜) E.compactOperatorIdeal.asIdeal T S hT hS

end Bost.Analytic.BanachPair
