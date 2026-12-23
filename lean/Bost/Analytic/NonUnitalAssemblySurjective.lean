module

public import Bost.Analytic.NonUnitalAssembly
public import Bost.CoefficientAssembly.CrossedAssemblySurjective

@[expose] public section

noncomputable section
open scoped Topology.Homotopy

namespace Bost.Analytic

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {G A : Type} [Group G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    (α : IsometricAction 𝕜 G A)

theorem nonUnitalCrossedAssembly_surjective (j : ℤ) :
    Function.Surjective (nonUnitalCrossedAssembly α j) := by
  letI := NormedAlgebra.restrictScalars ℝ 𝕜 (BanachUnitization 𝕜 A)
  exact nonUnitalCrossedAssembly_surjective_of_unitization α j
    (CoefficientAssembly.crossedAssembly_surjective (unitizationAction α) j)

def nonUnitalCrossedAssemblyEquiv_of_unitization (j : ℤ)
    (h : Function.Injective (CoefficientAssembly.crossedAssembly (unitizationAction α) j)) :=
  AddEquiv.ofBijective (nonUnitalCrossedAssembly α j)
    ⟨nonUnitalCrossedAssembly_injective_of_unitization α j h,
      nonUnitalCrossedAssembly_surjective α j⟩

end Bost.Analytic
