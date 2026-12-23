module

public import Bost.An.Complete
public import Bost.Strict
public import Bost.Coeff.Colimit
public import Bost.Coeff.Weights

@[expose] public section

noncomputable section
namespace Bost

theorem transfer (G : Type*) [Group G] (H : Subgroup G) (L : WordLen H) :
    TransferStatement L := An.transfer H L

theorem assembly_bijective (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective (assembly 𝕜 G j) :=
  assembly_bijective_of_transfer 𝕜 G (transfer G) j

theorem Spec.orbitAssembly_bijective (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective (Spec.orbitAssembly 𝕜 G j) :=
  Spec.orbitAssembly_bijective_of_transfer 𝕜 G (transfer G) j

theorem Strict.assembly_bijective (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective (Strict.assembly 𝕜 G j) :=
  Strict.assembly_bijective_of_transfer 𝕜 G (transfer G) j

theorem Strict.bost (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective (Strict.assembly ℂ G j) ∧ Function.Bijective (Strict.assembly ℝ G j) :=
  Strict.bost_of_transfer G (transfer G) j

end Bost
