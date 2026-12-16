import Bost.Loc.Inj

/-!
# Localisation of the matrix transfer

At each finite stage a product with sufficiently many translated Bott elements
lifts every class and annihilates the kernel of the map forgetting labels.
-/

namespace Bost

/-- The matrix transfer principle implies bijectivity of the assembly map. -/
theorem assembly_bijective_of_matrixTransfer (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    (G : Type*) [Group G] (hT : MatrixTransfer 𝕜 G) (j : ℤ) :
    Function.Bijective (assembly 𝕜 G j) :=
  assembly_of_stages 𝕜 G j (Loc.stage_inj hT) (Loc.stage_surj hT)

end Bost
