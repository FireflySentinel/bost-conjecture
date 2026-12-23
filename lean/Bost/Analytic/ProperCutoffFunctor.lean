module

public import Bost.Analytic.ProperCutoffK
public import Bost.Analytic.EquivariantCrossedK

@[expose] public section

noncomputable section
open scoped ZeroAtInfty
open CategoryTheory

namespace Bost.Analytic.ProperPatch

variable {G : Type*} [Group G]
variable (𝕜 : Type) [RCLike 𝕜]

abbrev coefficientAlgebra (Y : ProperPatch G) : EquivariantCStarAlgebra 𝕜 G where
  A := C₀(Y.Points, 𝕜)
  action := zeroAtInftyAction

abbrev restrictCoefficient {Y Z : ProperPatch G} (h : Y.space ⊆ Z.space) :
    coefficientAlgebra 𝕜 Z ⟶ coefficientAlgebra 𝕜 Y where
  hom := {
    __ := restrict h 𝕜
    map_star' := fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl }
  norm_le := norm_restrict_le h 𝕜
  equivariant := restrict_equivariant h 𝕜

end Bost.Analytic.ProperPatch
