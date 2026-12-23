module

public import Definitions.TopK.Blocks

@[expose] public section

noncomputable section

open scoped Classical unitInterval Topology Topology.Homotopy

open ContinuousMap

namespace Bost.TopK

open Matrix Spec Telescope GenLoop

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ α τ ρ : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]
    {N : Type} {A : Type*} [NormedRing A]

abbrev Cubes (A : Type*) [NormedRing A] (ι : Type) [Fintype ι] [DecidableEq ι] (N : Type) :=
  Ω^ N (Proj A ι) (reference A ι)

namespace Cubes

def inCoords (e : ι ≃ κ) (p : Cubes A ι N) : Cubes A κ N :=
  post (relabel e) (by exact (relabelMap (A := A) e).val.continuous)
    (by exact (relabelMap (A := A) e).property) p

def right (κ : Type) [Fintype κ] [DecidableEq κ] (p : Cubes A ι N) : Cubes A (ι ⊕ κ) N :=
  post (fun x => blockSum x (reference A κ))
    (by exact ((blockSumMap (A := A) (ι := ι) (κ := κ)).val.continuous.comp
      (continuous_id.prodMk continuous_const)))
    (by exact (blockSumMap (A := A) (ι := ι) (κ := κ)).property) p

def place (e : ι ⊕ α ≃ κ) (p : Cubes A ι N) : Cubes A κ N := inCoords e (right α p)

variable [NormedAlgebra 𝕜 A]

def susp (p : Cubes A ι N) : Cubes A (Next 𝕜 ι) (N ⊕ B 𝕜) :=
  Strict.smash (𝕜 := 𝕜) bott
    (by exact (bottMap (𝕜 := 𝕜) (A := A) (ι := ι)).val.continuous)
    (by exact (bottMap (𝕜 := 𝕜) (A := A) (ι := ι)).property.1)
    (by exact (bottMap (𝕜 := 𝕜) (A := A) (ι := ι)).property.2) p

end Cubes

end Bost.TopK
