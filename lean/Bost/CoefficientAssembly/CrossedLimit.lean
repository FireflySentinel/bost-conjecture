module

public import Bost.CoefficientAssembly.BottSystem
public import Bost.CoefficientAssembly.CrossedPointed

@[expose] public section

noncomputable section

namespace Bost.CoefficientAssembly
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
variable {X : Type*} [TopologicalSpace X] [MulAction G X]

def crossedSystem (α : IsometricAction 𝕜 G A) (x : X) : BottSystem 𝕜 (CrossedProduct α) where
  Space a := CrossedProjections α X (Telescope.Width 𝕜 a)
  topology _ := inferInstance
  base _ := crossedBasepoint x
  bott _ := crossedBott
  continuous_bott _ := continuous_crossedBott
  bott_base _ := crossedBott_base x
  bott_outer _ := crossedBott_outer x
  forget _ := crossedUnposition
  continuous_forget _ := continuous_crossedUnposition
  forget_base _ := crossedUnposition_basepoint x
  forget_bott _ := crossedUnposition_bott

variable [NeZero (BottData.d 𝕜)]

def crossedAssembly (α : IsometricAction 𝕜 G A) (j : ℤ) :
    (crossedSystem α (Proper.center (⊥ : Subgroup G)).val).Limit j →+
      TopK.K 𝕜 (CrossedProduct α) j :=
  (crossedSystem α (Proper.center (⊥ : Subgroup G)).val).evaluate j

end Bost.CoefficientAssembly
