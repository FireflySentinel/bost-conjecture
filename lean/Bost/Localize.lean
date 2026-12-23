module

public import Bost.Loc.Inj

@[expose] public section

namespace Bost

theorem assembly_bijective_of_matrixTransfer (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    (G : Type*) [Group G] (hT : MatrixTransfer 𝕜 G) (j : ℤ) :
    Function.Bijective (assembly 𝕜 G j) :=
  assembly_of_stages 𝕜 G j (Loc.stage_inj hT) (Loc.stage_surj hT)

end Bost
