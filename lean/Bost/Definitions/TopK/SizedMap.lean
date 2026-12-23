module

public import Definitions.TopK.Sized

@[expose] public section

noncomputable section

open scoped Classical unitInterval Topology Topology.Homotopy

open ContinuousMap

namespace Bost.TopK

open Matrix Spec Telescope GenLoop

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
    {j : ℤ} {N : Type}

variable {A D : Type*} [NormedRing A] [NormedRing D] [NormedAlgebra 𝕜 A] [NormedAlgebra 𝕜 D]
    (f : A →A[𝕜] D)

def onCubes (p : Cubes A ι N) : Cubes D ι N :=
  post (onProj f)
    (by
      apply Continuous.subtype_mk
      exact continuous_matrix fun i j => f.continuous.comp (continuous_subtype_val.matrix_elem i j))
    (by
      apply Subtype.ext
      have onBlocks (x y z w : Matrix ι ι A) : onMatrix f (fromBlocks x y z w) =
          fromBlocks (onMatrix f x) (onMatrix f y) (onMatrix f z) (onMatrix f w) :=
        fromBlocks_map x y z w f
      change onMatrix f (base ι A) = base ι D
      rw [base, onBlocks, map_one, map_zero]
      rfl) p

end Bost.TopK
