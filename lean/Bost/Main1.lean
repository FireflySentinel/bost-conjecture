module

public import Bost.Localize
public import Bost.Apply

@[expose] public section

noncomputable section

namespace Bost

theorem assembly_bijective_of_transfer (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (hT : ∀ (H : Subgroup G) (L : WordLen H), TransferStatement L) (j : ℤ) :
    Function.Bijective (assembly 𝕜 G j) :=
  assembly_bijective_of_matrixTransfer 𝕜 G (matrixTransfer_of_transfer 𝕜 G hT) j

end Bost
