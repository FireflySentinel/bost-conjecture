module

public import Definitions.Analytic.Kernel
public import Definitions.Analytic.Unitization
public import Definitions.CrossedProduct.Basic
public import Definitions.TopK.Map

@[expose] public section

noncomputable section

open scoped Classical Topology.Homotopy

namespace Bost.Analytic

section TopK

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {E Q : Type*} [NormedRing E] [NormedRing Q] [NormedAlgebra 𝕜 E] [NormedAlgebra 𝕜 Q]

abbrev RelativeK (q : E →A[𝕜] Q) (j : ℤ) := (TopK.map q j).ker

end TopK

open WithLp

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {I : Type*} [NonUnitalNormedRing I] [NormedSpace 𝕜 I]
    [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I]

abbrev NonUnitalK (j : ℤ) :=
  RelativeK (scalarQuotient 𝕜 (I := I)) j

end Bost.Analytic
